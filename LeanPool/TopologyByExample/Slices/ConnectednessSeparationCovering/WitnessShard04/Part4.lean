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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
import LeanPool.TopologyByExample.Spaces.CWCompactLandmarks
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DispersionTailOnePointNat
public import LeanPool.TopologyByExample.Spaces.DispersionTailSolomonScattered
public import LeanPool.TopologyByExample.Spaces.DoubleArrow
public import LeanPool.TopologyByExample.Spaces.DoubledBridgePoint
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.EverywhereDoubledLine
public import LeanPool.TopologyByExample.Spaces.FiniteSupportSequences
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.FreeUltrafilterTopology
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NonHausdorffBiconnectedAndDispersion
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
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
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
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
import LeanPool.TopologyByExample.Theorems.ComplementTopologyDispersion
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
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledArcs
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledMetacompact
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
public import LeanPool.TopologyByExample.Theorems.FortSpaces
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
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessCone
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness825 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior))) ∧ (RegularSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ErdosNormExtension)
    ⊕ (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior))) ∧ (¬(CompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) ∧ (¬(ParacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)))) := ⟨fact1149, fact1150, fact1151, fact1152, fact1153, fact1154,
    fact1155, fact1156, fact1157, fact1158, fact1159, fact1160, fact1161, fact1162, fact1163,
    fact1164, fact1165, fact1166, fact1167, fact1168, fact1169, fact1170, fact1171, fact1172,
    fact1173, fact1174, fact1175, fact1176, fact1177, fact1178⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises825 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Mysior)) = (fun i ↦ (135790655 : Nat).testBit i.val) :=
  Core.mk_realises 135790655 (dec_true fact1149) (dec_true fact1150) (dec_true fact1151) (dec_true
    fact1152) (dec_true fact1153) (dec_true fact1154) (dec_false fact1155) (dec_false fact1156)
    (dec_false fact1157) (dec_false fact1158) (dec_false fact1159) (dec_false fact1160) (dec_false
    fact1161) (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165)
    (dec_false fact1166) (dec_false fact1167) (dec_true fact1168) (dec_true fact1169) (dec_false
    fact1170) (dec_false fact1171) (dec_false fact1172) (dec_false fact1173) (dec_false fact1174)
    (dec_false fact1175) (dec_true fact1176) (dec_false fact1177) (dec_false fact1178)

/-- Existence of the indicated topological profile. -/
theorem existsRow825 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790655 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Mysior)), inferInstance,
    realises825⟩
-- 111111100000000000011000000100: sum(erdos-norm-extension, mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness826 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (RegularSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)))) := ⟨fact1179,
    fact1180, fact1181, fact1182, fact1183, fact1184, fact1185, fact1186, fact1187, fact1188,
    fact1190, fact1191, fact1192, fact1193, fact1194, fact1195, fact1196, fact1197, fact1198,
    fact1199, fact1200, fact1201, fact1202, fact1203, fact1204, fact1205, fact1206, fact1207,
    fact1208, fact1209⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises826 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.MADPsiSpace)) = (fun i ↦ (135790719 : Nat).testBit i.val) :=
  Core.mk_realises 135790719 (dec_true fact1179) (dec_true fact1180) (dec_true fact1181) (dec_true
    fact1182) (dec_true fact1183) (dec_true fact1184) (dec_true fact1185) (dec_false fact1186)
    (dec_false fact1187) (dec_false fact1188) (dec_false fact1190) (dec_false fact1191) (dec_false
    fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false fact1195) (dec_false fact1196)
    (dec_false fact1197) (dec_false fact1198) (dec_true fact1199) (dec_true fact1200) (dec_false
    fact1201) (dec_false fact1202) (dec_false fact1203) (dec_false fact1204) (dec_false fact1205)
    (dec_false fact1206) (dec_true fact1207) (dec_false fact1208) (dec_false fact1209)

/-- Existence of the indicated topological profile. -/
theorem existsRow826 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790719 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.MADPsiSpace)), inferInstance,
    realises826⟩
-- 111111111000000000011000000100: sum(erdos-norm-extension, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness828 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) ∧ (RegularSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace ((TopologyByExample.ErdosNormExtension)
    ⊕ (TopologyByExample.OmegaOne))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)))) :=
    ⟨Shared03.fact1164, Shared03.fact1166, Shared03.fact1167, Shared03.fact1174, Shared03.fact1154,
    Shared03.fact1163, Shared03.fact1145, Shared03.fact1158, fact1210, Shared03.fact1162, fact1212,
    fact1213, fact1214, fact1215, fact1216, fact1217, fact1218, fact1219, fact1220,
    Shared03.fact1171, Shared03.fact1169, Shared03.fact1172, Shared03.fact1175, fact1221, fact1222,
    Shared03.fact1155, Shared03.fact1139, Shared03.fact1150, fact1223, Shared03.fact1161⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises828 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) = (fun i ↦ (135791103 : Nat).testBit i.val) :=
  Core.mk_realises 135791103 (dec_true Shared03.fact1164) (dec_true Shared03.fact1166) (dec_true
    Shared03.fact1167) (dec_true Shared03.fact1174) (dec_true Shared03.fact1154) (dec_true
    Shared03.fact1163) (dec_true Shared03.fact1145) (dec_true Shared03.fact1158) (dec_true
    fact1210) (dec_false Shared03.fact1162) (dec_false fact1212) (dec_false fact1213) (dec_false
    fact1214) (dec_false fact1215) (dec_false fact1216) (dec_false fact1217) (dec_false fact1218)
    (dec_false fact1219) (dec_false fact1220) (dec_true Shared03.fact1171) (dec_true
    Shared03.fact1169) (dec_false Shared03.fact1172) (dec_false Shared03.fact1175) (dec_false
    fact1221) (dec_false fact1222) (dec_false Shared03.fact1155) (dec_false Shared03.fact1139)
    (dec_true Shared03.fact1150) (dec_false fact1223) (dec_false Shared03.fact1161)

/-- Existence of the indicated topological profile. -/
theorem existsRow828 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135791103 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)), inferInstance,
    realises828⟩
-- 100000000010000000100001000100: wedge(dispersion-tail-nat, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness854 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)))) := ⟨fact1225, fact1226, fact1227, fact1228, fact1229,
    fact1230, fact1231, fact1232, fact1233, fact1234, fact1235, fact1236, fact1237, fact1238,
    fact1239, fact1241, fact1243, fact1244, fact1245, fact1247, fact1250, fact1252, fact1254,
    fact1255, fact1256, fact1257, fact1258, fact1259, fact1260, fact1261⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises854 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionTailNat) (TopologyByExample.KhalimskyLine)) = (fun i ↦ (142869505
    : Nat).testBit i.val) :=
  Core.mk_realises 142869505 (dec_true fact1225) (dec_false fact1226) (dec_false fact1227)
    (dec_false fact1228) (dec_false fact1229) (dec_false fact1230) (dec_false fact1231) (dec_false
    fact1232) (dec_false fact1233) (dec_false fact1234) (dec_true fact1235) (dec_false fact1236)
    (dec_false fact1237) (dec_false fact1238) (dec_false fact1239) (dec_false fact1241) (dec_false
    fact1243) (dec_false fact1244) (dec_true fact1245) (dec_false fact1247) (dec_false fact1250)
    (dec_false fact1252) (dec_false fact1254) (dec_true fact1255) (dec_false fact1256) (dec_false
    fact1257) (dec_false fact1258) (dec_true fact1259) (dec_false fact1260) (dec_false fact1261)

/-- Existence of the indicated topological profile. -/
theorem existsRow854 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142869505 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionTailNat)
    (TopologyByExample.KhalimskyLine)), inferInstance, realises854⟩
-- 100000000010000011100001000100: dispersion-tail-nat

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness864 : (T0Space TopologyByExample.DispersionTailNat) ∧ (¬(T1Space
    TopologyByExample.DispersionTailNat)) ∧ (¬(T2Space TopologyByExample.DispersionTailNat)) ∧
    (¬(T25Space TopologyByExample.DispersionTailNat)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.DispersionTailNat)) ∧
    (¬(RegularSpace TopologyByExample.DispersionTailNat)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(NormalSpace TopologyByExample.DispersionTailNat)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.DispersionTailNat)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DispersionTailNat)) ∧ (PreconnectedSpace TopologyByExample.DispersionTailNat)
    ∧ (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.DispersionTailNat)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.DispersionTailNat)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.DispersionTailNat)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailNat)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionTailNat) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionTailNat) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailNat) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.DispersionTailNat)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.DispersionTailNat) ∧ (¬(DiscreteTopology
    TopologyByExample.DispersionTailNat)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DispersionTailNat)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionTailNat)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionTailNat) ∧ (¬(CompactSpace TopologyByExample.DispersionTailNat)) ∧
    (¬(ParacompactSpace TopologyByExample.DispersionTailNat)) := ⟨fact810, fact819, fact821,
    fact823, fact826, fact829, fact832, fact835, fact837, fact839, fact814, fact816, fact817,
    fact844, fact846, fact1240, fact813, fact812, fact825, fact1246, fact1249, fact1251, fact1253,
    fact809, fact1248, fact859, fact862, fact864, fact866, fact858⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises864 : Core.studyRow (TopologyByExample.DispersionTailNat) = (fun i ↦ (143066113 :
    Nat).testBit i.val) :=
  Core.mk_realises 143066113 (dec_true fact810) (dec_false fact819) (dec_false fact821) (dec_false
    fact823) (dec_false fact826) (dec_false fact829) (dec_false fact832) (dec_false fact835)
    (dec_false fact837) (dec_false fact839) (dec_true fact814) (dec_false fact816) (dec_false
    fact817) (dec_false fact844) (dec_false fact846) (dec_false fact1240) (dec_true fact813)
    (dec_true fact812) (dec_true fact825) (dec_false fact1246) (dec_false fact1249) (dec_false
    fact1251) (dec_false fact1253) (dec_true fact809) (dec_false fact1248) (dec_false fact859)
    (dec_false fact862) (dec_true fact864) (dec_false fact866) (dec_false fact858)

/-- Existence of the indicated topological profile. -/
theorem existsRow864 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (143066113 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DispersionTailNat), inferInstance, realises864⟩
-- 111111000000000000011001000100: sum(mysior-space, double-solomon-repeated-isolated-levels)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness871 : (T0Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T1Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T2Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T25Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (RegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) := ⟨fact1264,
    fact1267, fact1268, fact1272, fact1274, fact1275, fact1276, fact1277, fact1278, fact1279,
    fact1281, fact1282, fact1283, fact1289, fact1291, fact1293, fact1294, fact1295, fact1296,
    fact1298, fact1299, fact1300, fact1302, fact1303, fact1304, fact1306, fact1308, fact1310,
    fact1313, fact1315⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises871 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)) = (fun i ↦ (144179263 : Nat).testBit i.val) :=
  Core.mk_realises 144179263 (dec_true fact1264) (dec_true fact1267) (dec_true fact1268) (dec_true
    fact1272) (dec_true fact1274) (dec_true fact1275) (dec_false fact1276) (dec_false fact1277)
    (dec_false fact1278) (dec_false fact1279) (dec_false fact1281) (dec_false fact1282) (dec_false
    fact1283) (dec_false fact1289) (dec_false fact1291) (dec_false fact1293) (dec_false fact1294)
    (dec_false fact1295) (dec_false fact1296) (dec_true fact1298) (dec_true fact1299) (dec_false
    fact1300) (dec_false fact1302) (dec_true fact1303) (dec_false fact1304) (dec_false fact1306)
    (dec_false fact1308) (dec_true fact1310) (dec_false fact1313) (dec_false fact1315)

/-- Existence of the indicated topological profile. -/
theorem existsRow871 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179263 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonVariantDouble.Space)), inferInstance,
    realises871⟩
-- 111111100000000000011001000100: sum(mad-psi-space, double-solomon-repeated-isolated-levels)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness872 : (T0Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T1Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T2Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (T25Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (RegularSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(NormalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space))) ∧ (¬(CompactSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)))) := ⟨fact1316, fact1317, fact1318, fact1319,
    fact1320, fact1321, fact1322, fact1323, fact1324, fact1325, fact1326, fact1327, fact1328,
    fact1329, fact1330, fact1331, fact1332, fact1333, fact1334, fact1335, fact1336, fact1337,
    fact1338, fact1339, fact1340, fact1341, fact1342, fact1343, fact1344, fact1345⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises872 : Core.studyRow ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariantDouble.Space)) = (fun i ↦ (144179327 : Nat).testBit i.val) :=
  Core.mk_realises 144179327 (dec_true fact1316) (dec_true fact1317) (dec_true fact1318) (dec_true
    fact1319) (dec_true fact1320) (dec_true fact1321) (dec_true fact1322) (dec_false fact1323)
    (dec_false fact1324) (dec_false fact1325) (dec_false fact1326) (dec_false fact1327) (dec_false
    fact1328) (dec_false fact1329) (dec_false fact1330) (dec_false fact1331) (dec_false fact1332)
    (dec_false fact1333) (dec_false fact1334) (dec_true fact1335) (dec_true fact1336) (dec_false
    fact1337) (dec_false fact1338) (dec_true fact1339) (dec_false fact1340) (dec_false fact1341)
    (dec_false fact1342) (dec_true fact1343) (dec_false fact1344) (dec_false fact1345)

/-- Existence of the indicated topological profile. -/
theorem existsRow872 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179327 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariantDouble.Space)),
    inferInstance, realises872⟩
-- 000000010000000000000000000101: sum(double-pointed-reals, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness885 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))) := ⟨fact1346, fact1347, fact1348, fact1349, fact1350,
    fact1351, fact1352, fact1353, fact1354, fact1355, fact1357, fact1358, fact1359, fact1360,
    fact1361, fact1362, fact1363, fact1365, fact1366, fact1367, fact1368, fact1369, fact1370,
    fact1371, fact1372, fact1373, fact1374, fact1375, fact1376, fact1377⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises885 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))
    = (fun i ↦ (671088768 : Nat).testBit i.val) :=
  Core.mk_realises 671088768 (dec_false fact1346) (dec_false fact1347) (dec_false fact1348)
    (dec_false fact1349) (dec_false fact1350) (dec_false fact1351) (dec_false fact1352) (dec_true
    fact1353) (dec_false fact1354) (dec_false fact1355) (dec_false fact1357) (dec_false fact1358)
    (dec_false fact1359) (dec_false fact1360) (dec_false fact1361) (dec_false fact1362) (dec_false
    fact1363) (dec_false fact1365) (dec_false fact1366) (dec_false fact1367) (dec_false fact1368)
    (dec_false fact1369) (dec_false fact1370) (dec_false fact1371) (dec_false fact1372) (dec_false
    fact1373) (dec_false fact1374) (dec_true fact1375) (dec_false fact1376) (dec_true fact1377)

/-- Existence of the indicated topological profile. -/
theorem existsRow885 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088768 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)), inferInstance, realises885⟩
-- 000001111000000000000000000101: sum(double-pointed-reals, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness891 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(T25Space
    ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TotallyDisconnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TotallySeparatedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) := ⟨fact1378, fact1379, fact1380, fact1381, fact1382, fact1383,
    fact1384, fact1385, fact1386, fact1387, fact1389, fact1390, fact1391, fact1392, fact1393,
    fact1394, fact1395, fact1397, fact1398, fact1399, fact1400, fact1401, fact1402, fact1403,
    fact1404, fact1405, fact1406, fact1407, fact1408, fact1409⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises891 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))) = (fun i ↦ (671089120 : Nat).testBit i.val) :=
  Core.mk_realises 671089120 (dec_false fact1378) (dec_false fact1379) (dec_false fact1380)
    (dec_false fact1381) (dec_false fact1382) (dec_true fact1383) (dec_true fact1384) (dec_true
    fact1385) (dec_true fact1386) (dec_false fact1387) (dec_false fact1389) (dec_false fact1390)
    (dec_false fact1391) (dec_false fact1392) (dec_false fact1393) (dec_false fact1394) (dec_false
    fact1395) (dec_false fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false fact1400)
    (dec_false fact1401) (dec_false fact1402) (dec_false fact1403) (dec_false fact1404) (dec_false
    fact1405) (dec_false fact1406) (dec_true fact1407) (dec_false fact1408) (dec_true fact1409)

/-- Existence of the indicated topological profile. -/
theorem existsRow891 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089120 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint (WithDiscreteTopology ℝ))), inferInstance, realises891⟩
-- 000000000010000000000000000101: indiscrete-loop-blowup(dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness895 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain))))
    ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain))) := ⟨fact1410, fact1411, fact1414, fact1415,
    fact1416, fact1417, fact1418, fact1413, fact1419, fact1420, fact1421, fact1422, fact1423,
    fact1424, fact1425, fact1426, fact1427, fact1428, fact1429, fact1430, fact1431, fact1432,
    fact1433, fact1434, fact1435, fact1436, fact1437, fact1438, fact1439, fact1412⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises895 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (671089664 : Nat).testBit i.val) :=
  Core.mk_realises 671089664 (dec_false fact1410) (dec_false fact1411) (dec_false fact1414)
    (dec_false fact1415) (dec_false fact1416) (dec_false fact1417) (dec_false fact1418) (dec_false
    fact1413) (dec_false fact1419) (dec_false fact1420) (dec_true fact1421) (dec_false fact1422)
    (dec_false fact1423) (dec_false fact1424) (dec_false fact1425) (dec_false fact1426) (dec_false
    fact1427) (dec_false fact1428) (dec_false fact1429) (dec_false fact1430) (dec_false fact1431)
    (dec_false fact1432) (dec_false fact1433) (dec_false fact1434) (dec_false fact1435) (dec_false
    fact1436) (dec_false fact1437) (dec_true fact1438) (dec_false fact1439) (dec_true fact1412)

/-- Existence of the indicated topological profile. -/
theorem existsRow895 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089664 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.DispersionCantorChain)),
    inferInstance, realises895⟩
-- 000000000011000000000000000101: indiscrete-tail-blowup(uniform-cone(dispersion-cantor-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness908 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) := ⟨fact1441, fact1442, fact1447, fact1448,
    fact1449, fact1451, fact1453, fact1446, fact1455, fact1457, fact1460, fact1461, fact1462,
    fact1464, fact1466, fact1467, fact1468, fact1469, fact1470, fact1471, fact1472, fact1473,
    fact1474, fact1475, fact1478, fact1479, fact1480, fact1482, fact1484, fact1444⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises908 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))) = (fun i ↦
    (671091712 : Nat).testBit i.val) :=
  Core.mk_realises 671091712 (dec_false fact1441) (dec_false fact1442) (dec_false fact1447)
    (dec_false fact1448) (dec_false fact1449) (dec_false fact1451) (dec_false fact1453) (dec_false
    fact1446) (dec_false fact1455) (dec_false fact1457) (dec_true fact1460) (dec_true fact1461)
    (dec_false fact1462) (dec_false fact1464) (dec_false fact1466) (dec_false fact1467) (dec_false
    fact1468) (dec_false fact1469) (dec_false fact1470) (dec_false fact1471) (dec_false fact1472)
    (dec_false fact1473) (dec_false fact1474) (dec_false fact1475) (dec_false fact1478) (dec_false
    fact1479) (dec_false fact1480) (dec_true fact1482) (dec_false fact1484) (dec_true fact1444)

/-- Existence of the indicated topological profile. -/
theorem existsRow908 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091712 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))), inferInstance, realises908⟩
-- 000000000011100000000000000101: indiscrete-loop-blowup(uniform-cone(dispersion-cantor-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness918 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) := ⟨fact1485, fact1486, fact1489, fact1490,
    fact1491, fact1492, fact1493, fact1488, fact1494, fact1495, fact1496, fact1497, fact1499,
    fact1500, fact1501, fact1502, fact1503, fact1504, fact1505, fact1506, fact1507, fact1508,
    fact1509, fact1510, fact1512, fact1513, fact1514, fact1515, fact1516, fact1487⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises918 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))) = (fun i ↦
    (671095808 : Nat).testBit i.val) :=
  Core.mk_realises 671095808 (dec_false fact1485) (dec_false fact1486) (dec_false fact1489)
    (dec_false fact1490) (dec_false fact1491) (dec_false fact1492) (dec_false fact1493) (dec_false
    fact1488) (dec_false fact1494) (dec_false fact1495) (dec_true fact1496) (dec_true fact1497)
    (dec_true fact1499) (dec_false fact1500) (dec_false fact1501) (dec_false fact1502) (dec_false
    fact1503) (dec_false fact1504) (dec_false fact1505) (dec_false fact1506) (dec_false fact1507)
    (dec_false fact1508) (dec_false fact1509) (dec_false fact1510) (dec_false fact1512) (dec_false
    fact1513) (dec_false fact1514) (dec_true fact1515) (dec_false fact1516) (dec_true fact1487)

/-- Existence of the indicated topological profile. -/
theorem existsRow918 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671095808 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))), inferInstance, realises918⟩
-- 110000000011100000000000000101: uniform-cone(dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness920 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)))) ∧ (ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain))) := ⟨fact1517, fact1518, fact1519, fact1520,
    fact1521, fact1450, fact1452, fact1445, fact1454, fact1456, fact1459, fact1458, fact1498,
    fact1463, fact1465, fact1522, fact1524, fact1525, fact1526, fact1528, fact1531, fact1532,
    fact1533, fact1534, fact1530, fact1529, fact1535, fact1481, fact1483, fact1443⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises920 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (671095811 : Nat).testBit i.val) :=
  Core.mk_realises 671095811 (dec_true fact1517) (dec_true fact1518) (dec_false fact1519)
    (dec_false fact1520) (dec_false fact1521) (dec_false fact1450) (dec_false fact1452) (dec_false
    fact1445) (dec_false fact1454) (dec_false fact1456) (dec_true fact1459) (dec_true fact1458)
    (dec_true fact1498) (dec_false fact1463) (dec_false fact1465) (dec_false fact1522) (dec_false
    fact1524) (dec_false fact1525) (dec_false fact1526) (dec_false fact1528) (dec_false fact1531)
    (dec_false fact1532) (dec_false fact1533) (dec_false fact1534) (dec_false fact1530) (dec_false
    fact1529) (dec_false fact1535) (dec_true fact1481) (dec_false fact1483) (dec_true fact1443)

/-- Existence of the indicated topological profile. -/
theorem existsRow920 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671095811 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.DispersionCantorChain)), inferInstance,
    realises920⟩
-- 000000010011100000000000000101: uniform-cone(sum(double-pointed-reals, integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness921 : (¬(T0Space (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T1Space (TopologyByExample.UniformCone ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space (TopologyByExample.UniformCone ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))))
    ∧ (¬(CompactSpace (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))))) ∧ (ParacompactSpace (TopologyByExample.UniformCone ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom)))) := ⟨fact1536, fact1537, fact1538,
    fact1539, fact1540, fact1541, fact1542, fact1544, fact1545, fact1546, fact1548, fact1547,
    fact1549, fact1550, fact1551, fact1552, fact1554, fact1555, fact1556, fact1557, fact1558,
    fact1559, fact1560, fact1561, fact1563, fact1562, fact1564, fact1565, fact1566, fact1567⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises921 : Core.studyRow (TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.IntegerBroom))) = (fun i ↦ (671095936 : Nat).testBit i.val) :=
  Core.mk_realises 671095936 (dec_false fact1536) (dec_false fact1537) (dec_false fact1538)
    (dec_false fact1539) (dec_false fact1540) (dec_false fact1541) (dec_false fact1542) (dec_true
    fact1544) (dec_false fact1545) (dec_false fact1546) (dec_true fact1548) (dec_true fact1547)
    (dec_true fact1549) (dec_false fact1550) (dec_false fact1551) (dec_false fact1552) (dec_false
    fact1554) (dec_false fact1555) (dec_false fact1556) (dec_false fact1557) (dec_false fact1558)
    (dec_false fact1559) (dec_false fact1560) (dec_false fact1561) (dec_false fact1563) (dec_false
    fact1562) (dec_false fact1564) (dec_true fact1565) (dec_false fact1566) (dec_true fact1567)

/-- Existence of the indicated topological profile. -/
theorem existsRow921 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671095936 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.IntegerBroom))),
    inferInstance, realises921⟩
-- 000001111011100000000000000101: wedge( wedge( indiscrete-loop-blowup( long-circle), uniform-cone(
--   sum( double-arrow, pseudo-arc))), butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness927 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly))) :=
    ⟨fact1568, fact1569, fact1570, fact1571, fact1572, fact1573, fact1574, fact1575, fact1576,
    fact1578, fact1579, fact1580, fact1581, fact1582, fact1583, fact1584, fact1586, fact1588,
    fact1585, fact1589, fact1590, fact1591, fact1592, fact1593, fact1594, fact1595, fact1596,
    fact1601, fact1602, fact1607⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises927 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)) = (fun i ↦
    (671096288 : Nat).testBit i.val) :=
  Core.mk_realises 671096288 (dec_false fact1568) (dec_false fact1569) (dec_false fact1570)
    (dec_false fact1571) (dec_false fact1572) (dec_true fact1573) (dec_true fact1574) (dec_true
    fact1575) (dec_true fact1576) (dec_false fact1578) (dec_true fact1579) (dec_true fact1580)
    (dec_true fact1581) (dec_false fact1582) (dec_false fact1583) (dec_false fact1584) (dec_false
    fact1586) (dec_false fact1588) (dec_false fact1585) (dec_false fact1589) (dec_false fact1590)
    (dec_false fact1591) (dec_false fact1592) (dec_false fact1593) (dec_false fact1594) (dec_false
    fact1595) (dec_false fact1596) (dec_true fact1601) (dec_false fact1602) (dec_true fact1607)

/-- Existence of the indicated topological profile. -/
theorem existsRow927 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096288 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (TopologyByExample.Butterfly)),
    inferInstance, realises927⟩
-- 000001111000010000000000000101: sum(double-pointed-reals, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness940 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyRegularSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(PerfectlyNormalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(PreconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology
    Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(DiscreteTopology ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) := ⟨fact1608, fact1609, fact1610, fact1611, fact1612,
    fact1613, fact1614, fact1615, fact1616, fact1617, fact1619, fact1620, fact1621, fact1622,
    fact1623, fact1624, fact1625, fact1627, fact1628, fact1629, fact1630, fact1631, fact1632,
    fact1633, fact1634, fact1635, fact1636, fact1637, fact1638, fact1639⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises940 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (671097312 : Nat).testBit i.val) :=
  Core.mk_realises 671097312 (dec_false fact1608) (dec_false fact1609) (dec_false fact1610)
    (dec_false fact1611) (dec_false fact1612) (dec_true fact1613) (dec_true fact1614) (dec_true
    fact1615) (dec_true fact1616) (dec_false fact1617) (dec_false fact1619) (dec_false fact1620)
    (dec_false fact1621) (dec_true fact1622) (dec_false fact1623) (dec_false fact1624) (dec_false
    fact1625) (dec_false fact1627) (dec_false fact1628) (dec_false fact1629) (dec_false fact1630)
    (dec_false fact1631) (dec_false fact1632) (dec_false fact1633) (dec_false fact1634) (dec_false
    fact1635) (dec_false fact1636) (dec_true fact1637) (dec_false fact1638) (dec_true fact1639)

/-- Existence of the indicated topological profile. -/
theorem existsRow940 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097312 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.OpenLongRay)), inferInstance,
    realises940⟩
-- 000001111100011100000000000101: sum(double-pointed-reals, double-pointed-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1021 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (ℝ × WithTopology Bool ⊤))) ∧ (CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ ×
    WithTopology Bool ⊤))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))
    ∧ (CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology
    Bool ⊤)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology
    Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology
    Bool ⊤))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤))) := ⟨fact1640,
    fact1641, fact1642, fact1643, fact1644, fact1645, fact1646, fact1647, fact1648, fact1649,
    fact1650, fact1651, fact1652, fact1653, fact1654, fact1655, fact1656, fact1658, fact1659,
    fact1660, fact1661, fact1662, fact1663, fact1664, fact1665, fact1666, fact1667, fact1668,
    fact1669, fact1670⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1021 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)) =
    (fun i ↦ (671146976 : Nat).testBit i.val) :=
  Core.mk_realises 671146976 (dec_false fact1640) (dec_false fact1641) (dec_false fact1642)
    (dec_false fact1643) (dec_false fact1644) (dec_true fact1645) (dec_true fact1646) (dec_true
    fact1647) (dec_true fact1648) (dec_true fact1649) (dec_false fact1650) (dec_false fact1651)
    (dec_false fact1652) (dec_true fact1653) (dec_true fact1654) (dec_true fact1655) (dec_false
    fact1656) (dec_false fact1658) (dec_false fact1659) (dec_false fact1660) (dec_false fact1661)
    (dec_false fact1662) (dec_false fact1663) (dec_false fact1664) (dec_false fact1665) (dec_false
    fact1666) (dec_false fact1667) (dec_true fact1668) (dec_false fact1669) (dec_true fact1670)

/-- Existence of the indicated topological profile. -/
theorem existsRow1021 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146976 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (ℝ × WithTopology Bool ⊤)), inferInstance, realises1021⟩
-- 000000011011111100000000000101: wedge(real-line, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1033 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) := ⟨fact1671, fact1672, fact1673,
    fact1674, fact1675, fact1676, fact1677, fact1678, fact1679, fact1680, fact1681, fact1682,
    fact1683, fact1684, fact1685, fact1686, fact1688, fact1689, fact1687, fact1690, fact1691,
    fact1692, fact1693, fact1694, fact1695, fact1696, fact1697, fact1698, fact1699, fact1700⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1033 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))) = (fun i ↦ (671153536 :
    Nat).testBit i.val) :=
  Core.mk_realises 671153536 (dec_false fact1671) (dec_false fact1672) (dec_false fact1673)
    (dec_false fact1674) (dec_false fact1675) (dec_false fact1676) (dec_false fact1677) (dec_true
    fact1678) (dec_true fact1679) (dec_false fact1680) (dec_true fact1681) (dec_true fact1682)
    (dec_true fact1683) (dec_true fact1684) (dec_true fact1685) (dec_true fact1686) (dec_false
    fact1688) (dec_false fact1689) (dec_false fact1687) (dec_false fact1690) (dec_false fact1691)
    (dec_false fact1692) (dec_false fact1693) (dec_false fact1694) (dec_false fact1695) (dec_false
    fact1696) (dec_false fact1697) (dec_true fact1698) (dec_false fact1699) (dec_true fact1700)

/-- Existence of the indicated topological profile. -/
theorem existsRow1033 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153536 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))), inferInstance, realises1033⟩
-- 000001111111111100000000000101: double-pointed-reals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1037 : (¬(T0Space (ℝ × WithTopology Bool ⊤))) ∧ (¬(T1Space (ℝ × WithTopology Bool
    ⊤))) ∧ (¬(T2Space (ℝ × WithTopology Bool ⊤))) ∧ (¬(T25Space (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (ℝ × WithTopology Bool ⊤))) ∧ (RegularSpace (ℝ
    × WithTopology Bool ⊤)) ∧ (CompletelyRegularSpace (ℝ × WithTopology Bool ⊤)) ∧ (NormalSpace (ℝ
    × WithTopology Bool ⊤)) ∧ (CompletelyNormalSpace (ℝ × WithTopology Bool ⊤)) ∧
    (PerfectlyNormalSpace (ℝ × WithTopology Bool ⊤)) ∧ (PreconnectedSpace (ℝ × WithTopology Bool
    ⊤)) ∧ (TopologyByExample.PathPreconnectedSpace (ℝ × WithTopology Bool ⊤)) ∧
    (TopologyByExample.ArcConnectedSpace (ℝ × WithTopology Bool ⊤)) ∧ (LocallyConnectedSpace (ℝ ×
    WithTopology Bool ⊤)) ∧ (LocallyPathConnectedSpace (ℝ × WithTopology Bool ⊤)) ∧
    (TopologyByExample.LocallyArcConnectedSpace (ℝ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.BiconnectedSpace (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.HasDispersionPoint (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TotallyDisconnectedSpace (ℝ × WithTopology Bool ⊤))) ∧ (¬(TotallySeparatedSpace (ℝ ×
    WithTopology Bool ⊤))) ∧ (¬(ZeroDimensionalSpace (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace (ℝ × WithTopology Bool ⊤))) ∧ (¬(DiscreteTopology (ℝ ×
    WithTopology Bool ⊤))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℝ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.CountablyMetacompactSpace (ℝ × WithTopology Bool ⊤)) ∧ (¬(CompactSpace (ℝ ×
    WithTopology Bool ⊤))) ∧ (ParacompactSpace (ℝ × WithTopology Bool ⊤)) := ⟨Shared03.fact836,
    Shared01.fact229, Shared01.fact230, Shared01.fact235, Shared01.fact196, Shared03.fact821,
    Shared01.fact180, Shared01.fact220, Shared01.fact179, Shared01.fact224, Shared01.fact184,
    Shared01.fact223, Shared03.fact812, Shared01.fact209, Shared01.fact210, Shared01.fact205,
    fact1701, fact1702, Shared01.fact226, Shared03.fact815, Shared01.fact231, Shared01.fact233,
    Shared01.fact238, Shared01.fact225, Shared01.fact192, Shared01.fact215, Shared01.fact176,
    Shared01.fact190, Shared01.fact172, Shared01.fact222⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1037 : Core.studyRow (ℝ × WithTopology Bool ⊤) = (fun i ↦ (671154144 :
    Nat).testBit i.val) :=
  Core.mk_realises 671154144 (dec_false Shared03.fact836) (dec_false Shared01.fact229) (dec_false
    Shared01.fact230) (dec_false Shared01.fact235) (dec_false Shared01.fact196) (dec_true
    Shared03.fact821) (dec_true Shared01.fact180) (dec_true Shared01.fact220) (dec_true
    Shared01.fact179) (dec_true Shared01.fact224) (dec_true Shared01.fact184) (dec_true
    Shared01.fact223) (dec_true Shared03.fact812) (dec_true Shared01.fact209) (dec_true
    Shared01.fact210) (dec_true Shared01.fact205) (dec_false fact1701) (dec_false fact1702)
    (dec_false Shared01.fact226) (dec_false Shared03.fact815) (dec_false Shared01.fact231)
    (dec_false Shared01.fact233) (dec_false Shared01.fact238) (dec_false Shared01.fact225)
    (dec_false Shared01.fact192) (dec_false Shared01.fact215) (dec_false Shared01.fact176)
    (dec_true Shared01.fact190) (dec_false Shared01.fact172) (dec_true Shared01.fact222)

/-- Existence of the indicated topological profile. -/
theorem existsRow1037 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671154144 : Nat).testBit i.val) :=
  ⟨(ℝ × WithTopology Bool ⊤), inferInstance, realises1037⟩
-- 000000000010000000100000000101: product(dispersion-cantor-chain, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1042 : (¬(T0Space ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.DispersionCantorChain)
    × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.DispersionCantorChain)
    × (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.DispersionCantorChain)
    × (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.DispersionCantorChain)
    × (WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.DispersionCantorChain) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤))) := ⟨fact1703, fact1704,
    fact1705, fact1706, fact1707, fact1708, fact1709, fact1710, fact1711, fact1712, fact1713,
    fact1714, fact1715, fact1716, fact1717, fact1718, fact1719, fact1720, fact1721, fact1722,
    fact1723, fact1724, fact1725, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731,
    fact1732⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1042 : Core.studyRow ((TopologyByExample.DispersionCantorChain) × (WithTopology
    Bool ⊤)) = (fun i ↦ (671351808 : Nat).testBit i.val) :=
  Core.mk_realises 671351808 (dec_false fact1703) (dec_false fact1704) (dec_false fact1705)
    (dec_false fact1706) (dec_false fact1707) (dec_false fact1708) (dec_false fact1709) (dec_false
    fact1710) (dec_false fact1711) (dec_false fact1712) (dec_true fact1713) (dec_false fact1714)
    (dec_false fact1715) (dec_false fact1716) (dec_false fact1717) (dec_false fact1718) (dec_false
    fact1719) (dec_false fact1720) (dec_true fact1721) (dec_false fact1722) (dec_false fact1723)
    (dec_false fact1724) (dec_false fact1725) (dec_false fact1726) (dec_false fact1727) (dec_false
    fact1728) (dec_false fact1729) (dec_true fact1730) (dec_false fact1731) (dec_true fact1732)

/-- Existence of the indicated topological profile. -/
theorem existsRow1042 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671351808 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.DispersionCantorChain) × (WithTopology Bool ⊤)), inferInstance, realises1042⟩
-- 110000000010000000100000000101: wedge(cofinite-reals, dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1044 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.DispersionCantorChain))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.DispersionCantorChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain))) := ⟨fact1733, fact1734, fact1735, fact1736,
    fact1737, fact1738, fact1739, fact1740, fact1741, fact1742, fact1743, fact1744, fact1745,
    fact1746, fact1747, fact1748, fact1749, fact1750, fact1751, fact1752, fact1753, fact1754,
    fact1755, fact1756, fact1757, fact1758, fact1759, fact1760, fact1761, fact1762⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1044 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (671351811 : Nat).testBit i.val) :=
  Core.mk_realises 671351811 (dec_true fact1733) (dec_true fact1734) (dec_false fact1735)
    (dec_false fact1736) (dec_false fact1737) (dec_false fact1738) (dec_false fact1739) (dec_false
    fact1740) (dec_false fact1741) (dec_false fact1742) (dec_true fact1743) (dec_false fact1744)
    (dec_false fact1745) (dec_false fact1746) (dec_false fact1747) (dec_false fact1748) (dec_false
    fact1749) (dec_false fact1750) (dec_true fact1751) (dec_false fact1752) (dec_false fact1753)
    (dec_false fact1754) (dec_false fact1755) (dec_false fact1756) (dec_false fact1757) (dec_false
    fact1758) (dec_false fact1759) (dec_true fact1760) (dec_false fact1761) (dec_true fact1762)

/-- Existence of the indicated topological profile. -/
theorem existsRow1044 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671351811 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.DispersionCantorChain)), inferInstance, realises1044⟩
-- 100000000010000011100000000101: wedge(sierpinski-space, dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1072 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain))) := ⟨fact1763, fact1764, fact1765, fact1766,
    fact1767, fact1768, fact1769, fact1770, fact1771, fact1772, fact1773, fact1774, fact1775,
    fact1776, fact1777, fact1778, fact1780, fact1779, fact1781, fact1782, fact1783, fact1784,
    fact1785, fact1786, fact1787, fact1788, fact1789, fact1790, fact1791, fact1792⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1072 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (671548417 : Nat).testBit i.val) :=
  Core.mk_realises 671548417 (dec_true fact1763) (dec_false fact1764) (dec_false fact1765)
    (dec_false fact1766) (dec_false fact1767) (dec_false fact1768) (dec_false fact1769) (dec_false
    fact1770) (dec_false fact1771) (dec_false fact1772) (dec_true fact1773) (dec_false fact1774)
    (dec_false fact1775) (dec_false fact1776) (dec_false fact1777) (dec_false fact1778) (dec_true
    fact1780) (dec_true fact1779) (dec_true fact1781) (dec_false fact1782) (dec_false fact1783)
    (dec_false fact1784) (dec_false fact1785) (dec_false fact1786) (dec_false fact1787) (dec_false
    fact1788) (dec_false fact1789) (dec_true fact1790) (dec_false fact1791) (dec_true fact1792)

/-- Existence of the indicated topological profile. -/
theorem existsRow1072 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671548417 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.DispersionCantorChain)),
    inferInstance, realises1072⟩
-- 110000000000000000010000000101: sum(dispersion-cantor-chain, dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1073 : (T0Space ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain))) ∧ (T1Space
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain))) ∧
    (¬(T2Space ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T25Space
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(RegularSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(NormalSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain))) ∧
    (¬(CompactSpace ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)))) ∧ (ParacompactSpace
    ((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain))) :=
    ⟨fact1793, fact1794, fact1795, fact1796, fact1797, fact1798, fact1799, fact1800, fact1801,
    fact1802, fact1803, fact1804, fact1805, fact1806, fact1807, fact1808, fact1809, fact1810,
    fact1811, fact1812, fact1813, fact1814, fact1815, fact1816, fact1817, fact1818, fact1819,
    fact1820, fact1821, fact1822⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1073 : Core.studyRow ((TopologyByExample.DispersionCantorChain) ⊕
    (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (671612931 : Nat).testBit i.val) :=
  Core.mk_realises 671612931 (dec_true fact1793) (dec_true fact1794) (dec_false fact1795)
    (dec_false fact1796) (dec_false fact1797) (dec_false fact1798) (dec_false fact1799) (dec_false
    fact1800) (dec_false fact1801) (dec_false fact1802) (dec_false fact1803) (dec_false fact1804)
    (dec_false fact1805) (dec_false fact1806) (dec_false fact1807) (dec_false fact1808) (dec_false
    fact1809) (dec_false fact1810) (dec_false fact1811) (dec_true fact1812) (dec_false fact1813)
    (dec_false fact1814) (dec_false fact1815) (dec_false fact1816) (dec_false fact1817) (dec_false
    fact1818) (dec_false fact1819) (dec_true fact1820) (dec_false fact1821) (dec_true fact1822)

/-- Existence of the indicated topological profile. -/
theorem existsRow1073 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671612931 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.DispersionCantorChain) ⊕ (TopologyByExample.DispersionCantorChain)),
    inferInstance, realises1073⟩
-- 110000000010000010010000000101: doubled-bridge-point

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1089 : (T0Space TopologyByExample.DoubledBridgePoint) ∧ (T1Space
    TopologyByExample.DoubledBridgePoint) ∧ (¬(T2Space TopologyByExample.DoubledBridgePoint)) ∧
    (¬(T25Space TopologyByExample.DoubledBridgePoint)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.DoubledBridgePoint)) ∧
    (¬(RegularSpace TopologyByExample.DoubledBridgePoint)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(NormalSpace TopologyByExample.DoubledBridgePoint))
    ∧ (¬(CompletelyNormalSpace TopologyByExample.DoubledBridgePoint)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (PreconnectedSpace
    TopologyByExample.DoubledBridgePoint) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.DoubledBridgePoint) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DoubledBridgePoint) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(DiscreteTopology
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DoubledBridgePoint)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DoubledBridgePoint) ∧ (¬(CompactSpace TopologyByExample.DoubledBridgePoint))
    ∧ (ParacompactSpace TopologyByExample.DoubledBridgePoint) := ⟨fact1826, fact1828, fact1829,
    fact1830, fact1831, fact1832, fact1833, fact1835, fact1836, fact1837, fact1838, fact1840,
    fact1841, fact1842, fact1843, fact1844, fact1823, fact1827, fact1839, fact1845, fact1848,
    fact1849, fact1851, fact1852, fact1854, fact1853, fact1855, fact1858, fact1824, fact1856⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1089 : Core.studyRow (TopologyByExample.DoubledBridgePoint) = (fun i ↦ (671679491
    : Nat).testBit i.val) :=
  Core.mk_realises 671679491 (dec_true fact1826) (dec_true fact1828) (dec_false fact1829)
    (dec_false fact1830) (dec_false fact1831) (dec_false fact1832) (dec_false fact1833) (dec_false
    fact1835) (dec_false fact1836) (dec_false fact1837) (dec_true fact1838) (dec_false fact1840)
    (dec_false fact1841) (dec_false fact1842) (dec_false fact1843) (dec_false fact1844) (dec_true
    fact1823) (dec_false fact1827) (dec_false fact1839) (dec_true fact1845) (dec_false fact1848)
    (dec_false fact1849) (dec_false fact1851) (dec_false fact1852) (dec_false fact1854) (dec_false
    fact1853) (dec_false fact1855) (dec_true fact1858) (dec_false fact1824) (dec_true fact1856)

/-- Existence of the indicated topological profile. -/
theorem existsRow1089 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671679491 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DoubledBridgePoint), inferInstance, realises1089⟩
-- 110000000010000011010000000101: wedge(knaster-kuratowski-fan, dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1093 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.DispersionCantorChain))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain))) := ⟨fact1859, fact1860, fact1861, fact1862,
    fact1863, fact1864, fact1865, fact1866, fact1867, fact1868, fact1869, fact1870, fact1871,
    fact1872, fact1873, fact1874, fact1876, fact1875, fact1877, fact1878, fact1879, fact1880,
    fact1881, fact1882, fact1883, fact1884, fact1885, fact1886, fact1887, fact1888⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1093 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.DispersionCantorChain)) = (fun i ↦
    (671810563 : Nat).testBit i.val) :=
  Core.mk_realises 671810563 (dec_true fact1859) (dec_true fact1860) (dec_false fact1861)
    (dec_false fact1862) (dec_false fact1863) (dec_false fact1864) (dec_false fact1865) (dec_false
    fact1866) (dec_false fact1867) (dec_false fact1868) (dec_true fact1869) (dec_false fact1870)
    (dec_false fact1871) (dec_false fact1872) (dec_false fact1873) (dec_false fact1874) (dec_true
    fact1876) (dec_true fact1875) (dec_false fact1877) (dec_true fact1878) (dec_false fact1879)
    (dec_false fact1880) (dec_false fact1881) (dec_false fact1882) (dec_false fact1883) (dec_false
    fact1884) (dec_false fact1885) (dec_true fact1886) (dec_false fact1887) (dec_true fact1888)

/-- Existence of the indicated topological profile. -/
theorem existsRow1093 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671810563 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.DispersionCantorChain)), inferInstance, realises1093⟩
-- 110000000010000011110000000101: dispersion-cantor-chain

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1100 : (T0Space TopologyByExample.DispersionCantorChain) ∧ (T1Space
    TopologyByExample.DispersionCantorChain) ∧ (¬(T2Space TopologyByExample.DispersionCantorChain))
    ∧ (¬(T25Space TopologyByExample.DispersionCantorChain)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.DispersionCantorChain)) ∧
    (¬(RegularSpace TopologyByExample.DispersionCantorChain)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(NormalSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DispersionCantorChain)) ∧ (PreconnectedSpace
    TopologyByExample.DispersionCantorChain) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionCantorChain) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionCantorChain) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionCantorChain) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionCantorChain) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(DiscreteTopology
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DispersionCantorChain)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionCantorChain)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionCantorChain) ∧ (¬(CompactSpace
    TopologyByExample.DispersionCantorChain)) ∧ (ParacompactSpace
    TopologyByExample.DispersionCantorChain) := ⟨Shared03.fact118, Shared03.fact106,
    Shared03.fact94, Shared03.fact121, Shared03.fact105, Shared03.fact117, Shared03.fact101,
    Shared03.fact93, Shared03.fact97, Shared03.fact116, Shared03.fact102, Shared03.fact115,
    Shared03.fact89, Shared03.fact112, Shared03.fact114, Shared03.fact111, Shared03.fact85,
    Shared03.fact84, Shared03.fact91, Shared03.fact113, Shared03.fact119, Shared03.fact120,
    Shared03.fact122, Shared03.fact103, Shared03.fact104, Shared03.fact95, Shared03.fact96,
    fact1134, Shared03.fact86, Shared03.fact90⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1100 : Core.studyRow (TopologyByExample.DispersionCantorChain) = (fun i ↦
    (672072707 : Nat).testBit i.val) :=
  Core.mk_realises 672072707 (dec_true Shared03.fact118) (dec_true Shared03.fact106) (dec_false
    Shared03.fact94) (dec_false Shared03.fact121) (dec_false Shared03.fact105) (dec_false
    Shared03.fact117) (dec_false Shared03.fact101) (dec_false Shared03.fact93) (dec_false
    Shared03.fact97) (dec_false Shared03.fact116) (dec_true Shared03.fact102) (dec_false
    Shared03.fact115) (dec_false Shared03.fact89) (dec_false Shared03.fact112) (dec_false
    Shared03.fact114) (dec_false Shared03.fact111) (dec_true Shared03.fact85) (dec_true
    Shared03.fact84) (dec_true Shared03.fact91) (dec_true Shared03.fact113) (dec_false
    Shared03.fact119) (dec_false Shared03.fact120) (dec_false Shared03.fact122) (dec_false
    Shared03.fact103) (dec_false Shared03.fact104) (dec_false Shared03.fact95) (dec_false
    Shared03.fact96) (dec_true fact1134) (dec_false Shared03.fact86) (dec_true Shared03.fact90)

/-- Existence of the indicated topological profile. -/
theorem existsRow1100 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (672072707 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DispersionCantorChain), inferInstance, realises1100⟩
-- 111111110000000000011000000101: product(erdos-norm-extension, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1102 : (T0Space ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ)))) ∧ (RegularSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (NormalSpace ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ErdosNormExtension)
    × (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ×
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ErdosNormExtension)
    × (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ×
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.ErdosNormExtension)
    × (OnePoint (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace
    ((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ)))) := ⟨fact1889,
    fact1890, fact1891, fact1892, fact1893, fact1894, fact1895, fact1897, fact1899, fact1900,
    fact1902, fact1904, fact1905, fact1906, fact1907, fact1908, fact1910, fact1911, fact1913,
    fact1914, fact1915, fact1916, fact1917, fact1918, fact1919, fact1920, fact1921, fact1922,
    fact1923, fact1896⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1102 : Core.studyRow ((TopologyByExample.ErdosNormExtension) × (OnePoint
    (WithDiscreteTopology ℝ))) = (fun i ↦ (672661759 : Nat).testBit i.val) :=
  Core.mk_realises 672661759 (dec_true fact1889) (dec_true fact1890) (dec_true fact1891) (dec_true
    fact1892) (dec_true fact1893) (dec_true fact1894) (dec_true fact1895) (dec_true fact1897)
    (dec_false fact1899) (dec_false fact1900) (dec_false fact1902) (dec_false fact1904) (dec_false
    fact1905) (dec_false fact1906) (dec_false fact1907) (dec_false fact1908) (dec_false fact1910)
    (dec_false fact1911) (dec_false fact1913) (dec_true fact1914) (dec_true fact1915) (dec_false
    fact1916) (dec_false fact1917) (dec_false fact1918) (dec_false fact1919) (dec_false fact1920)
    (dec_false fact1921) (dec_true fact1922) (dec_false fact1923) (dec_true fact1896)

/-- Existence of the indicated topological profile. -/
theorem existsRow1102 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (672661759 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) × (OnePoint (WithDiscreteTopology ℝ))), inferInstance,
    realises1102⟩
-- 111111111000000000011000000101: sum(fort-uncountable, erdos-norm-extension)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1103 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T1Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T2Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T25Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension))) ∧ (RegularSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (CompletelyNormalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension))) ∧ (¬(PerfectlyNormalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(DiscreteTopology ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (¬(CompactSpace ((OnePoint (WithDiscreteTopology ℝ))
    ⊕ (TopologyByExample.ErdosNormExtension)))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension))) := ⟨fact1924, fact1925,
    fact1926, fact1927, fact1928, fact1929, fact1930, fact1931, fact1932, fact1933, fact1934,
    fact1935, fact1936, fact1937, fact1938, fact1939, fact1940, fact1941, fact1942, fact1943,
    fact1944, fact1945, fact1946, fact1947, fact1948, fact1949, fact1950, fact1951, fact1952,
    fact1953⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1103 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ErdosNormExtension)) = (fun i ↦ (672662015 : Nat).testBit i.val) :=
  Core.mk_realises 672662015 (dec_true fact1924) (dec_true fact1925) (dec_true fact1926) (dec_true
    fact1927) (dec_true fact1928) (dec_true fact1929) (dec_true fact1930) (dec_true fact1931)
    (dec_true fact1932) (dec_false fact1933) (dec_false fact1934) (dec_false fact1935) (dec_false
    fact1936) (dec_false fact1937) (dec_false fact1938) (dec_false fact1939) (dec_false fact1940)
    (dec_false fact1941) (dec_false fact1942) (dec_true fact1943) (dec_true fact1944) (dec_false
    fact1945) (dec_false fact1946) (dec_false fact1947) (dec_false fact1948) (dec_false fact1949)
    (dec_false fact1950) (dec_true fact1951) (dec_false fact1952) (dec_true fact1953)

/-- Existence of the indicated topological profile. -/
theorem existsRow1103 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (672662015 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ErdosNormExtension)), inferInstance,
    realises1103⟩
-- 111111111100000000011000000101: sum(appert-space, erdos-norm-extension)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1104 : (T0Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T1Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T2Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (T25Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧ (RegularSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))
    ∧ (NormalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Appert)
    ⊕ (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) ∧ (¬(CompactSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)))) ∧ (ParacompactSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension))) := ⟨fact1954, fact1955, fact1956, fact1957, fact1958,
    fact1959, fact1960, fact1961, fact1962, fact1963, fact1966, fact1967, fact1968, fact1969,
    fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1964, fact1976, fact1977,
    fact1978, fact1965, fact1979, fact1980, fact1981, fact1982, fact1983⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1104 : Core.studyRow ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ErdosNormExtension)) = (fun i ↦ (672662527 : Nat).testBit i.val) :=
  Core.mk_realises 672662527 (dec_true fact1954) (dec_true fact1955) (dec_true fact1956) (dec_true
    fact1957) (dec_true fact1958) (dec_true fact1959) (dec_true fact1960) (dec_true fact1961)
    (dec_true fact1962) (dec_true fact1963) (dec_false fact1966) (dec_false fact1967) (dec_false
    fact1968) (dec_false fact1969) (dec_false fact1970) (dec_false fact1971) (dec_false fact1972)
    (dec_false fact1973) (dec_false fact1974) (dec_true fact1975) (dec_true fact1964) (dec_false
    fact1976) (dec_false fact1977) (dec_false fact1978) (dec_false fact1965) (dec_false fact1979)
    (dec_false fact1980) (dec_true fact1981) (dec_false fact1982) (dec_true fact1983)

/-- Existence of the indicated topological profile. -/
theorem existsRow1104 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (672662527 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (TopologyByExample.ErdosNormExtension)), inferInstance,
    realises1104⟩
-- 111111110000000000011110000101: product(fort-uncountable, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1113 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧ (T1Space ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ))) ∧ (T2Space ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (T25Space ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧ (CompletelyRegularSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (¬(CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(PreconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ))) ∧ (TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology
    ℝ)) × (ℚ))) ∧ (TotallySeparatedSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (ZeroDimensionalSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧
    (¬(DiscreteTopology ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ))) ∧
    (¬(CompactSpace ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) × (ℚ))) := ⟨fact1984, fact1985, fact1986, fact1987, fact1988,
    fact1989, fact1990, fact1992, fact1993, fact1995, fact1997, fact2000, fact2001, fact2002,
    fact2003, fact2004, fact2005, fact2006, fact2011, fact2012, fact2013, fact2014, fact2015,
    fact2016, fact2017, fact2018, fact2019, fact2020, fact2021, fact1991⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1113 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)) = (fun i ↦
    (678953215 : Nat).testBit i.val) :=
  Core.mk_realises 678953215 (dec_true fact1984) (dec_true fact1985) (dec_true fact1986) (dec_true
    fact1987) (dec_true fact1988) (dec_true fact1989) (dec_true fact1990) (dec_true fact1992)
    (dec_false fact1993) (dec_false fact1995) (dec_false fact1997) (dec_false fact2000) (dec_false
    fact2001) (dec_false fact2002) (dec_false fact2003) (dec_false fact2004) (dec_false fact2005)
    (dec_false fact2006) (dec_false fact2011) (dec_true fact2012) (dec_true fact2013) (dec_true
    fact2014) (dec_true fact2015) (dec_false fact2016) (dec_false fact2017) (dec_false fact2018)
    (dec_false fact2019) (dec_true fact2020) (dec_false fact2021) (dec_true fact1991)

/-- Existence of the indicated topological profile. -/
theorem existsRow1113 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (678953215 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) × (ℚ)), inferInstance, realises1113⟩
-- 111111111000000000011110000101: sum(fort-uncountable, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1114 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (T1Space ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (T2Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (T25Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (CompletelyRegularSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (¬(PerfectlyNormalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (ZeroDimensionalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ))) ∧
    (¬(CompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℚ))) := ⟨fact2022, fact2023, fact2024, fact2025, fact2026,
    fact2027, fact2028, fact2029, fact2030, fact2031, fact2032, fact2033, fact2034, fact2035,
    fact2036, fact2037, fact2038, fact2039, fact2040, fact2041, fact2042, fact2043, fact2044,
    fact2045, fact2046, fact2047, fact2048, fact2049, fact2050, fact2051⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1114 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)) = (fun i ↦
    (678953471 : Nat).testBit i.val) :=
  Core.mk_realises 678953471 (dec_true fact2022) (dec_true fact2023) (dec_true fact2024) (dec_true
    fact2025) (dec_true fact2026) (dec_true fact2027) (dec_true fact2028) (dec_true fact2029)
    (dec_true fact2030) (dec_false fact2031) (dec_false fact2032) (dec_false fact2033) (dec_false
    fact2034) (dec_false fact2035) (dec_false fact2036) (dec_false fact2037) (dec_false fact2038)
    (dec_false fact2039) (dec_false fact2040) (dec_true fact2041) (dec_true fact2042) (dec_true
    fact2043) (dec_true fact2044) (dec_false fact2045) (dec_false fact2046) (dec_false fact2047)
    (dec_false fact2048) (dec_true fact2049) (dec_false fact2050) (dec_true fact2051)

/-- Existence of the indicated topological profile. -/
theorem existsRow1114 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (678953471 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℚ)), inferInstance, realises1114⟩
-- 100000000010000000100001000101: wedge(khalimsky-line, dispersion-tail-one-point-nat)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1125 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat))) := ⟨fact2057, fact2066, fact2070, fact2072,
    fact2074, fact2079, fact2080, fact2081, fact2083, fact2085, fact2086, fact2087, fact2088,
    fact2090, fact2092, fact2094, fact2096, fact2097, fact2098, fact2100, fact2103, fact2105,
    fact2107, fact2108, fact2109, fact2111, fact2113, fact2117, fact2118, fact2120⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1125 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailOnePointNat)) = (fun i ↦
    (679740417 : Nat).testBit i.val) :=
  Core.mk_realises 679740417 (dec_true fact2057) (dec_false fact2066) (dec_false fact2070)
    (dec_false fact2072) (dec_false fact2074) (dec_false fact2079) (dec_false fact2080) (dec_false
    fact2081) (dec_false fact2083) (dec_false fact2085) (dec_true fact2086) (dec_false fact2087)
    (dec_false fact2088) (dec_false fact2090) (dec_false fact2092) (dec_false fact2094) (dec_false
    fact2096) (dec_false fact2097) (dec_true fact2098) (dec_false fact2100) (dec_false fact2103)
    (dec_false fact2105) (dec_false fact2107) (dec_true fact2108) (dec_false fact2109) (dec_false
    fact2111) (dec_false fact2113) (dec_true fact2117) (dec_false fact2118) (dec_true fact2120)

/-- Existence of the indicated topological profile. -/
theorem existsRow1125 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679740417 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailOnePointNat)), inferInstance, realises1125⟩
-- 111111111000000000011111000101: sum(appert-space, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1132 : (T0Space ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))))
    ∧ (T1Space ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (T2Space
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (T25Space
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (RegularSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompletelyRegularSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (NormalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompletelyNormalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (ZeroDimensionalSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) := ⟨fact2121, fact2122, fact2123, fact2124, fact2125, fact2126,
    fact2127, fact2128, fact2129, fact2130, fact2133, fact2136, fact2137, fact2138, fact2139,
    fact2140, fact2141, fact2144, fact2135, fact2145, fact2131, fact2146, fact2147, fact2134,
    fact2132, fact2148, fact2149, fact2150, fact2143, fact2142⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1132 : Core.studyRow ((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))) = (fun i ↦ (687342079 : Nat).testBit i.val) :=
  Core.mk_realises 687342079 (dec_true fact2121) (dec_true fact2122) (dec_true fact2123) (dec_true
    fact2124) (dec_true fact2125) (dec_true fact2126) (dec_true fact2127) (dec_true fact2128)
    (dec_true fact2129) (dec_false fact2130) (dec_false fact2133) (dec_false fact2136) (dec_false
    fact2137) (dec_false fact2138) (dec_false fact2139) (dec_false fact2140) (dec_false fact2141)
    (dec_false fact2144) (dec_false fact2135) (dec_true fact2145) (dec_true fact2131) (dec_true
    fact2146) (dec_true fact2147) (dec_true fact2134) (dec_false fact2132) (dec_false fact2148)
    (dec_false fact2149) (dec_true fact2150) (dec_false fact2143) (dec_true fact2142)

/-- Existence of the indicated topological profile. -/
theorem existsRow1132 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (687342079 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (OnePoint (WithDiscreteTopology ℝ))), inferInstance, realises1132⟩
-- 111111111100011100000000010101: sum(unit-interval, finite-support-sequences)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1140 : (T0Space ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))) ∧
    (T1Space ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))) ∧ (T2Space
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))) ∧ (RegularSpace ((unitInterval)
    ⊕ (TopologyByExample.FiniteSupportSequences))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (NormalSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(TotallyDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(TotallySeparatedSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)))) ∧
    (TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences)))) ∧ (ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.FiniteSupportSequences))) := ⟨fact2155, fact2156, fact2157, fact2161,
    fact2162, fact2164, fact2169, fact2170, fact2173, fact2174, fact2176, fact2177, fact2178,
    fact2182, fact2183, fact2184, fact2185, fact2193, fact2194, fact2192, fact2197, fact2199,
    fact2201, fact2204, fact2207, fact2208, fact2210, fact2213, fact2216, fact2217⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1140 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences))
    = (fun i ↦ (704701439 : Nat).testBit i.val) :=
  Core.mk_realises 704701439 (dec_true fact2155) (dec_true fact2156) (dec_true fact2157) (dec_true
    fact2161) (dec_true fact2162) (dec_true fact2164) (dec_true fact2169) (dec_true fact2170)
    (dec_true fact2173) (dec_true fact2174) (dec_false fact2176) (dec_false fact2177) (dec_false
    fact2178) (dec_true fact2182) (dec_true fact2183) (dec_true fact2184) (dec_false fact2185)
    (dec_false fact2193) (dec_false fact2194) (dec_false fact2192) (dec_false fact2197) (dec_false
    fact2199) (dec_false fact2201) (dec_false fact2204) (dec_false fact2207) (dec_true fact2208)
    (dec_false fact2210) (dec_true fact2213) (dec_false fact2216) (dec_true fact2217)

/-- Existence of the indicated topological profile. -/
theorem existsRow1140 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704701439 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.FiniteSupportSequences)), inferInstance, realises1140⟩
-- 111111111111111100000000010101: finite-support-sequences

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1141 : (T0Space TopologyByExample.FiniteSupportSequences) ∧ (T1Space
    TopologyByExample.FiniteSupportSequences) ∧ (T2Space TopologyByExample.FiniteSupportSequences)
    ∧ (T25Space TopologyByExample.FiniteSupportSequences) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.FiniteSupportSequences) ∧
    (RegularSpace TopologyByExample.FiniteSupportSequences) ∧ (CompletelyRegularSpace
    TopologyByExample.FiniteSupportSequences) ∧ (NormalSpace
    TopologyByExample.FiniteSupportSequences) ∧ (CompletelyNormalSpace
    TopologyByExample.FiniteSupportSequences) ∧ (PerfectlyNormalSpace
    TopologyByExample.FiniteSupportSequences) ∧ (PreconnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (LocallyConnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (LocallyPathConnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.FiniteSupportSequences) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (¬(DiscreteTopology
    TopologyByExample.FiniteSupportSequences)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.FiniteSupportSequences) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.FiniteSupportSequences) ∧ (¬(CompactSpace
    TopologyByExample.FiniteSupportSequences)) ∧ (ParacompactSpace
    TopologyByExample.FiniteSupportSequences) := ⟨fact2154, fact2153, fact2152, fact2160, fact2159,
    fact2163, fact2168, fact2166, fact2172, fact2171, fact2195, fact2187, fact2186, fact2181,
    fact2180, fact2179, fact2218, fact2219, fact2220, fact2191, fact2196, fact2198, fact2200,
    fact2203, fact2206, fact2151, fact2209, fact2212, fact2215, fact2165⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1141 : Core.studyRow (TopologyByExample.FiniteSupportSequences) = (fun i ↦
    (704708607 : Nat).testBit i.val) :=
  Core.mk_realises 704708607 (dec_true fact2154) (dec_true fact2153) (dec_true fact2152) (dec_true
    fact2160) (dec_true fact2159) (dec_true fact2163) (dec_true fact2168) (dec_true fact2166)
    (dec_true fact2172) (dec_true fact2171) (dec_true fact2195) (dec_true fact2187) (dec_true
    fact2186) (dec_true fact2181) (dec_true fact2180) (dec_true fact2179) (dec_false fact2218)
    (dec_false fact2219) (dec_false fact2220) (dec_false fact2191) (dec_false fact2196) (dec_false
    fact2198) (dec_false fact2200) (dec_false fact2203) (dec_false fact2206) (dec_true fact2151)
    (dec_false fact2209) (dec_true fact2212) (dec_false fact2215) (dec_true fact2165)

/-- Existence of the indicated topological profile. -/
theorem existsRow1141 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704708607 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.FiniteSupportSequences), inferInstance, realises1141⟩
-- 111111111100000000011000011101: erdos-norm-extension

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1158 : (T0Space TopologyByExample.ErdosNormExtension) ∧ (T1Space
    TopologyByExample.ErdosNormExtension) ∧ (T2Space TopologyByExample.ErdosNormExtension) ∧
    (T25Space TopologyByExample.ErdosNormExtension) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ErdosNormExtension) ∧ (RegularSpace TopologyByExample.ErdosNormExtension) ∧
    (CompletelyRegularSpace TopologyByExample.ErdosNormExtension) ∧ (NormalSpace
    TopologyByExample.ErdosNormExtension) ∧ (CompletelyNormalSpace
    TopologyByExample.ErdosNormExtension) ∧ (PerfectlyNormalSpace
    TopologyByExample.ErdosNormExtension) ∧ (¬(PreconnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ErdosNormExtension) ∧ (TotallyDisconnectedSpace
    TopologyByExample.ErdosNormExtension) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ErdosNormExtension)) ∧ (¬(DiscreteTopology
    TopologyByExample.ErdosNormExtension)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.ErdosNormExtension) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ErdosNormExtension) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ErdosNormExtension) ∧ (¬(CompactSpace TopologyByExample.ErdosNormExtension))
    ∧ (ParacompactSpace TopologyByExample.ErdosNormExtension) := ⟨Shared03.fact144,
    Shared03.fact133, Shared03.fact130, Shared03.fact147, Shared03.fact140, Shared03.fact141,
    Shared03.fact135, Shared03.fact131, Shared03.fact128, Shared03.fact127, fact1901, fact1903,
    fact2221, fact652, fact654, fact656, fact2222, fact2223, fact1912, Shared03.fact145,
    Shared03.fact132, Shared03.fact146, Shared03.fact148, Shared03.fact143, fact651,
    Shared03.fact126, Shared03.fact125, Shared03.fact138, fact671, Shared03.fact129⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1158 : Core.studyRow (TopologyByExample.ErdosNormExtension) = (fun i ↦ (773325823
    : Nat).testBit i.val) :=
  Core.mk_realises 773325823 (dec_true Shared03.fact144) (dec_true Shared03.fact133) (dec_true
    Shared03.fact130) (dec_true Shared03.fact147) (dec_true Shared03.fact140) (dec_true
    Shared03.fact141) (dec_true Shared03.fact135) (dec_true Shared03.fact131) (dec_true
    Shared03.fact128) (dec_true Shared03.fact127) (dec_false fact1901) (dec_false fact1903)
    (dec_false fact2221) (dec_false fact652) (dec_false fact654) (dec_false fact656) (dec_false
    fact2222) (dec_false fact2223) (dec_false fact1912) (dec_true Shared03.fact145) (dec_true
    Shared03.fact132) (dec_false Shared03.fact146) (dec_false Shared03.fact148) (dec_false
    Shared03.fact143) (dec_false fact651) (dec_true Shared03.fact126) (dec_true Shared03.fact125)
    (dec_true Shared03.fact138) (dec_false fact671) (dec_true Shared03.fact129)

/-- Existence of the indicated topological profile. -/
theorem existsRow1158 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (773325823 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ErdosNormExtension), inferInstance, realises1158⟩
-- 000001111000000000000000000111: indiscrete-loop-blowup(fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1172 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint (WithDiscreteTopology ℝ)))) := ⟨fact2225, fact2226, fact2227, fact2228, fact2229,
    fact2230, fact2231, fact2232, fact2233, fact2234, fact2235, fact2236, fact2237, fact2238,
    fact2239, fact2240, fact2241, fact2242, fact2243, fact2244, fact2245, fact2246, fact2247,
    fact2248, fact2249, fact2250, fact2251, fact2252, fact2253, fact2254⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1172 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    (WithDiscreteTopology ℝ))) = (fun i ↦ (939524576 : Nat).testBit i.val) :=
  Core.mk_realises 939524576 (dec_false fact2225) (dec_false fact2226) (dec_false fact2227)
    (dec_false fact2228) (dec_false fact2229) (dec_true fact2230) (dec_true fact2231) (dec_true
    fact2232) (dec_true fact2233) (dec_false fact2234) (dec_false fact2235) (dec_false fact2236)
    (dec_false fact2237) (dec_false fact2238) (dec_false fact2239) (dec_false fact2240) (dec_false
    fact2241) (dec_false fact2242) (dec_false fact2243) (dec_false fact2244) (dec_false fact2245)
    (dec_false fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false fact2249) (dec_false
    fact2250) (dec_false fact2251) (dec_true fact2252) (dec_true fact2253) (dec_true fact2254)

/-- Existence of the indicated topological profile. -/
theorem existsRow1172 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524576 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (OnePoint (WithDiscreteTopology ℝ))), inferInstance,
    realises1172⟩
-- 111111111100000000000000000111: sum(unit-interval, sum(unit-interval, double-arrow))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1175 : (T0Space ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T1Space ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T2Space ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T25Space ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧ (RegularSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (CompletelyRegularSpace ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))
    ∧ (NormalSpace ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (CompletelyNormalSpace ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (PerfectlyNormalSpace ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (¬(PreconnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(LocallyConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(LocallyPathConnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TotallyDisconnectedSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TotallySeparatedSpace ((unitInterval) ⊕
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(ZeroDimensionalSpace ((unitInterval)
    ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (CompactSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (ParacompactSpace ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) := ⟨fact2256, fact2258, fact2260, fact2262, fact2264,
    fact2266, fact2268, fact2270, fact2273, fact2275, fact2277, fact2278, fact2279, fact2281,
    fact2285, fact2288, fact2289, fact2292, fact2293, fact2291, fact2295, fact2297, fact2299,
    fact2304, fact2306, fact2308, fact2311, fact2313, fact2315, fact2317⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1175 : Core.studyRow ((unitInterval) ⊕ ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) = (fun i ↦ (939525119 : Nat).testBit i.val) :=
  Core.mk_realises 939525119 (dec_true fact2256) (dec_true fact2258) (dec_true fact2260) (dec_true
    fact2262) (dec_true fact2264) (dec_true fact2266) (dec_true fact2268) (dec_true fact2270)
    (dec_true fact2273) (dec_true fact2275) (dec_false fact2277) (dec_false fact2278) (dec_false
    fact2279) (dec_false fact2281) (dec_false fact2285) (dec_false fact2288) (dec_false fact2289)
    (dec_false fact2292) (dec_false fact2293) (dec_false fact2291) (dec_false fact2295) (dec_false
    fact2297) (dec_false fact2299) (dec_false fact2304) (dec_false fact2306) (dec_false fact2308)
    (dec_false fact2311) (dec_true fact2313) (dec_true fact2315) (dec_true fact2317)

/-- Existence of the indicated topological profile. -/
theorem existsRow1175 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525119 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))), inferInstance,
    realises1175⟩
-- 111111111110000000000000000111: product(uniform-cone(sum(double-arrow, pseudo-arc)), pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1188 : (T0Space ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PreconnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (ParacompactSpace
    ((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2318, fact2319, fact2320, fact2321,
    fact2322, fact2323, fact2324, fact2326, fact2330, fact2329, fact2331, fact2333, fact2334,
    fact2335, fact2336, fact2337, fact2339, fact2340, fact2341, fact2343, fact2344, fact2345,
    fact2346, fact2347, fact2351, fact2352, fact2355, fact2356, fact2357, fact2358⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1188 : Core.studyRow ((TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (939526143 : Nat).testBit i.val) :=
  Core.mk_realises 939526143 (dec_true fact2318) (dec_true fact2319) (dec_true fact2320) (dec_true
    fact2321) (dec_true fact2322) (dec_true fact2323) (dec_true fact2324) (dec_true fact2326)
    (dec_true fact2330) (dec_true fact2329) (dec_true fact2331) (dec_false fact2333) (dec_false
    fact2334) (dec_false fact2335) (dec_false fact2336) (dec_false fact2337) (dec_false fact2339)
    (dec_false fact2340) (dec_false fact2341) (dec_false fact2343) (dec_false fact2344) (dec_false
    fact2345) (dec_false fact2346) (dec_false fact2347) (dec_false fact2351) (dec_false fact2352)
    (dec_false fact2355) (dec_true fact2356) (dec_true fact2357) (dec_true fact2358)

/-- Existence of the indicated topological profile. -/
theorem existsRow1188 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939526143 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ×
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1188⟩
-- 100000000011100000000000000111: uniform-cone(dispersion-tail-one-point-nat)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1200 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat))) := ⟨fact2359, fact2360, fact2361, fact2362,
    fact2363, fact2364, fact2365, fact2366, fact2367, fact2368, fact2370, fact2369, fact2371,
    fact2372, fact2373, fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2380,
    fact2381, fact2382, fact2384, fact2383, fact2385, fact2386, fact2387, fact2388⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1200 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailOnePointNat)) = (fun i ↦ (939531265 : Nat).testBit i.val) :=
  Core.mk_realises 939531265 (dec_true fact2359) (dec_false fact2360) (dec_false fact2361)
    (dec_false fact2362) (dec_false fact2363) (dec_false fact2364) (dec_false fact2365) (dec_false
    fact2366) (dec_false fact2367) (dec_false fact2368) (dec_true fact2370) (dec_true fact2369)
    (dec_true fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false fact2374) (dec_false
    fact2375) (dec_false fact2376) (dec_false fact2377) (dec_false fact2378) (dec_false fact2379)
    (dec_false fact2380) (dec_false fact2381) (dec_false fact2382) (dec_false fact2384) (dec_false
    fact2383) (dec_false fact2385) (dec_true fact2386) (dec_true fact2387) (dec_true fact2388)

/-- Existence of the indicated topological profile. -/
theorem existsRow1200 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531265 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.DispersionTailOnePointNat)), inferInstance,
    realises1200⟩
-- 111111111111100000000000000111: uniform-cone(sum(unit-interval, double-arrow))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1211 : (T0Space (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T1Space (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T2Space (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (T25Space (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (RegularSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (CompletelyRegularSpace (TopologyByExample.UniformCone
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧ (NormalSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (CompletelyNormalSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone ((unitInterval)
    ⊕ (TopologyByExample.DoubleArrow))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) ∧
    (CompactSpace (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)))) ∧ (ParacompactSpace (TopologyByExample.UniformCone
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)))) := ⟨fact2389, fact2390, fact2391,
    fact2392, fact2393, fact2394, fact2395, fact2397, fact2399, fact2398, fact2401, fact2400,
    fact2402, fact2403, fact2404, fact2405, fact2406, fact2407, fact2408, fact2410, fact2413,
    fact2414, fact2412, fact2415, fact2417, fact2416, fact2418, fact2419, fact2420, fact2421⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1211 : Core.studyRow (TopologyByExample.UniformCone ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) = (fun i ↦ (939532287 : Nat).testBit i.val) :=
  Core.mk_realises 939532287 (dec_true fact2389) (dec_true fact2390) (dec_true fact2391) (dec_true
    fact2392) (dec_true fact2393) (dec_true fact2394) (dec_true fact2395) (dec_true fact2397)
    (dec_true fact2399) (dec_true fact2398) (dec_true fact2401) (dec_true fact2400) (dec_true
    fact2402) (dec_false fact2403) (dec_false fact2404) (dec_false fact2405) (dec_false fact2406)
    (dec_false fact2407) (dec_false fact2408) (dec_false fact2410) (dec_false fact2413) (dec_false
    fact2414) (dec_false fact2412) (dec_false fact2415) (dec_false fact2417) (dec_false fact2416)
    (dec_false fact2418) (dec_true fact2419) (dec_true fact2420) (dec_true fact2421)

/-- Existence of the indicated topological profile. -/
theorem existsRow1211 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532287 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))),
    inferInstance, realises1211⟩
-- 000001111100011000000000000111: indiscrete-loop-blowup(finite-discrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1263 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Bool)))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Bool)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (Bool)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Bool))) := ⟨fact2422, fact2423, fact2426, fact2427,
    fact2428, fact2429, fact2430, fact2431, fact2432, fact2434, fact2435, fact2436, fact2437,
    fact2438, fact2424, fact2425, fact2439, fact2440, fact2441, fact2442, fact2443, fact2444,
    fact2445, fact2446, fact2447, fact2448, fact2449, fact2450, fact2451, fact2452⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1263 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (Bool)) = (fun i ↦
    (939549664 : Nat).testBit i.val) :=
  Core.mk_realises 939549664 (dec_false fact2422) (dec_false fact2423) (dec_false fact2426)
    (dec_false fact2427) (dec_false fact2428) (dec_true fact2429) (dec_true fact2430) (dec_true
    fact2431) (dec_true fact2432) (dec_true fact2434) (dec_false fact2435) (dec_false fact2436)
    (dec_false fact2437) (dec_true fact2438) (dec_true fact2424) (dec_false fact2425) (dec_false
    fact2439) (dec_false fact2440) (dec_false fact2441) (dec_false fact2442) (dec_false fact2443)
    (dec_false fact2444) (dec_false fact2445) (dec_false fact2446) (dec_false fact2447) (dec_false
    fact2448) (dec_false fact2449) (dec_true fact2450) (dec_true fact2451) (dec_true fact2452)

/-- Existence of the indicated topological profile. -/
theorem existsRow1263 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939549664 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (Bool)), inferInstance, realises1263⟩
-- 100000010000011100000000000111: wedge(finite-discrete, open-extension(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1288 : (T0Space (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (Bool) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (Bool) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (Bool) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) := ⟨fact2453,
    fact2454, fact2455, fact2456, fact2457, fact2458, fact2459, fact2460, fact2461, fact2462,
    fact2463, fact2464, fact2465, fact2466, fact2467, fact2468, fact2469, fact2470, fact2471,
    fact2472, fact2473, fact2474, fact2475, fact2476, fact2477, fact2478, fact2479, fact2480,
    fact2481, fact2482⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1288 : Core.studyRow (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) = (fun i ↦ (939581569 :
    Nat).testBit i.val) :=
  Core.mk_realises 939581569 (dec_true fact2453) (dec_false fact2454) (dec_false fact2455)
    (dec_false fact2456) (dec_false fact2457) (dec_false fact2458) (dec_false fact2459) (dec_true
    fact2460) (dec_false fact2461) (dec_false fact2462) (dec_false fact2463) (dec_false fact2464)
    (dec_false fact2465) (dec_true fact2466) (dec_true fact2467) (dec_true fact2468) (dec_false
    fact2469) (dec_false fact2470) (dec_false fact2471) (dec_false fact2472) (dec_false fact2473)
    (dec_false fact2474) (dec_false fact2475) (dec_false fact2476) (dec_false fact2477) (dec_false
    fact2478) (dec_false fact2479) (dec_true fact2480) (dec_true fact2481) (dec_true fact2482)

/-- Existence of the indicated topological profile. -/
theorem existsRow1288 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581569 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))), inferInstance, realises1288⟩
-- 000000011011111100000000000111: wedge(unit-interval, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1306 : (¬(T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) := ⟨fact2483, fact2484, fact2485, fact2486, fact2487, fact2488,
    fact2489, fact2490, fact2491, fact2492, fact2493, fact2494, fact2495, fact2496, fact2497,
    fact2498, fact2500, fact2501, fact2499, fact2502, fact2503, fact2504, fact2505, fact2506,
    fact2507, fact2508, fact2509, fact2510, fact2511, fact2512⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1306 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))) = (fun i ↦ (939588992 :
    Nat).testBit i.val) :=
  Core.mk_realises 939588992 (dec_false fact2483) (dec_false fact2484) (dec_false fact2485)
    (dec_false fact2486) (dec_false fact2487) (dec_false fact2488) (dec_false fact2489) (dec_true
    fact2490) (dec_true fact2491) (dec_false fact2492) (dec_true fact2493) (dec_true fact2494)
    (dec_true fact2495) (dec_true fact2496) (dec_true fact2497) (dec_true fact2498) (dec_false
    fact2500) (dec_false fact2501) (dec_false fact2499) (dec_false fact2502) (dec_false fact2503)
    (dec_false fact2504) (dec_false fact2505) (dec_false fact2506) (dec_false fact2507) (dec_false
    fact2508) (dec_false fact2509) (dec_true fact2510) (dec_true fact2511) (dec_true fact2512)

/-- Existence of the indicated topological profile. -/
theorem existsRow1306 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588992 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))), inferInstance, realises1306⟩
-- 111111111000000000010000000111: sum(fort-uncountable, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1377 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (ParacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2513, fact2514, fact2515, fact2516,
    fact2517, fact2518, fact2519, fact2520, fact2521, fact2522, fact2523, fact2524, fact2525,
    fact2526, fact2527, fact2528, fact2529, fact2531, fact2532, fact2533, fact2534, fact2535,
    fact2536, fact2537, fact2538, fact2539, fact2540, fact2541, fact2542, fact2543⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1377 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (940048895 : Nat).testBit i.val) :=
  Core.mk_realises 940048895 (dec_true fact2513) (dec_true fact2514) (dec_true fact2515) (dec_true
    fact2516) (dec_true fact2517) (dec_true fact2518) (dec_true fact2519) (dec_true fact2520)
    (dec_true fact2521) (dec_false fact2522) (dec_false fact2523) (dec_false fact2524) (dec_false
    fact2525) (dec_false fact2526) (dec_false fact2527) (dec_false fact2528) (dec_false fact2529)
    (dec_false fact2531) (dec_false fact2532) (dec_true fact2533) (dec_false fact2534) (dec_false
    fact2535) (dec_false fact2536) (dec_false fact2537) (dec_false fact2538) (dec_false fact2539)
    (dec_false fact2540) (dec_true fact2541) (dec_true fact2542) (dec_true fact2543)

/-- Existence of the indicated topological profile. -/
theorem existsRow1377 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940048895 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PseudoArcConstruction.Space)),
    inferInstance, realises1377⟩
-- 111111111100000000010000000111: sum(sum(double-arrow, pseudo-arc), pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1378 : (T0Space (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space (((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space (((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space (((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PreconnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallySeparatedSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (ParacompactSpace
    (((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2544, fact2545, fact2546, fact2547,
    fact2548, fact2549, fact2550, fact2551, fact2553, fact2554, fact2555, fact2556, fact2557,
    fact2558, fact2559, fact2560, fact2561, fact2563, fact2564, fact2566, fact2567, fact2568,
    fact2569, fact2570, fact2571, fact2572, fact2573, fact2574, fact2575, fact2576⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1378 : Core.studyRow (((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (940049407 : Nat).testBit i.val) :=
  Core.mk_realises 940049407 (dec_true fact2544) (dec_true fact2545) (dec_true fact2546) (dec_true
    fact2547) (dec_true fact2548) (dec_true fact2549) (dec_true fact2550) (dec_true fact2551)
    (dec_true fact2553) (dec_true fact2554) (dec_false fact2555) (dec_false fact2556) (dec_false
    fact2557) (dec_false fact2558) (dec_false fact2559) (dec_false fact2560) (dec_false fact2561)
    (dec_false fact2563) (dec_false fact2564) (dec_true fact2566) (dec_false fact2567) (dec_false
    fact2568) (dec_false fact2569) (dec_false fact2570) (dec_false fact2571) (dec_false fact2572)
    (dec_false fact2573) (dec_true fact2574) (dec_true fact2575) (dec_true fact2576)

/-- Existence of the indicated topological profile. -/
theorem existsRow1378 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940049407 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1378⟩
-- 000001111000000000000010000111: sum(fort-uncountable, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1398 : (¬(T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool
    ⊤))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) ∧ (CompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))) := ⟨fact2577, fact2578, fact2579, fact2580,
    fact2581, fact2582, fact2583, fact2584, fact2585, fact2586, fact2587, fact2588, fact2589,
    fact2590, fact2591, fact2592, fact2593, fact2594, fact2595, fact2596, fact2597, fact2598,
    fact2599, fact2600, fact2601, fact2602, fact2603, fact2604, fact2605, fact2606⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1398 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤))
    = (fun i ↦ (943718880 : Nat).testBit i.val) :=
  Core.mk_realises 943718880 (dec_false fact2577) (dec_false fact2578) (dec_false fact2579)
    (dec_false fact2580) (dec_false fact2581) (dec_true fact2582) (dec_true fact2583) (dec_true
    fact2584) (dec_true fact2585) (dec_false fact2586) (dec_false fact2587) (dec_false fact2588)
    (dec_false fact2589) (dec_false fact2590) (dec_false fact2591) (dec_false fact2592) (dec_false
    fact2593) (dec_false fact2594) (dec_false fact2595) (dec_false fact2596) (dec_false fact2597)
    (dec_false fact2598) (dec_true fact2599) (dec_false fact2600) (dec_false fact2601) (dec_false
    fact2602) (dec_false fact2603) (dec_true fact2604) (dec_true fact2605) (dec_true fact2606)

/-- Existence of the indicated topological profile. -/
theorem existsRow1398 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (943718880 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (WithTopology Bool ⊤)), inferInstance, realises1398⟩
-- 000001111100011100000010000111: sum(finite-discrete, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1401 : (¬(T0Space ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T1Space ((Bool) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space ((Bool) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (RegularSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (CompletelyRegularSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (NormalSpace ((Bool) ⊕ (WithTopology
    (ℝ) ⊤))) ∧ (CompletelyNormalSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (PerfectlyNormalSpace
    ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (¬(PreconnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (LocallyConnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (LocallyPathConnectedSpace ((Bool) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕ (WithTopology
    (ℝ) ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (ZeroDimensionalSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (CompactSpace
    ((Bool) ⊕ (WithTopology (ℝ) ⊤))) ∧ (ParacompactSpace ((Bool) ⊕ (WithTopology (ℝ) ⊤))) :=
    ⟨fact2607, fact2608, fact2609, fact2610, fact2611, fact2612, fact2613, fact2614, fact2615,
    fact2616, fact2618, fact2619, fact2620, fact2621, fact2622, fact2623, fact2624, fact2625,
    fact2626, fact2627, fact2628, fact2629, fact2630, fact2631, fact2632, fact2633, fact2634,
    fact2635, fact2636, fact2637⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1401 : Core.studyRow ((Bool) ⊕ (WithTopology (ℝ) ⊤)) = (fun i ↦ (943776736 :
    Nat).testBit i.val) :=
  Core.mk_realises 943776736 (dec_false fact2607) (dec_false fact2608) (dec_false fact2609)
    (dec_false fact2610) (dec_false fact2611) (dec_true fact2612) (dec_true fact2613) (dec_true
    fact2614) (dec_true fact2615) (dec_true fact2616) (dec_false fact2618) (dec_false fact2619)
    (dec_false fact2620) (dec_true fact2621) (dec_true fact2622) (dec_true fact2623) (dec_false
    fact2624) (dec_false fact2625) (dec_false fact2626) (dec_false fact2627) (dec_false fact2628)
    (dec_false fact2629) (dec_true fact2630) (dec_false fact2631) (dec_false fact2632) (dec_false
    fact2633) (dec_false fact2634) (dec_true fact2635) (dec_true fact2636) (dec_true fact2637)

/-- Existence of the indicated topological profile. -/
theorem existsRow1401 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (943776736 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (WithTopology (ℝ) ⊤)), inferInstance, realises1401⟩
-- 111111111000000000011110000111: sum(cantor-set, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1407 : (T0Space ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (T1Space ((ℕ
    → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (T2Space ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T25Space ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (RegularSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (CompletelyRegularSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (NormalSpace ((ℕ
    → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (CompletelyNormalSpace ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyConnectedSpace ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ →
    Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (TotallyDisconnectedSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (TotallySeparatedSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (ZeroDimensionalSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(DiscreteTopology ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (CompactSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))))
    ∧ (ParacompactSpace ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) := ⟨fact2638, fact2639,
    fact2640, fact2641, fact2642, fact2643, fact2644, fact2645, fact2646, fact2647, fact2649,
    fact2650, fact2651, fact2652, fact2653, fact2654, fact2655, fact2656, fact2657, fact2658,
    fact2659, fact2660, fact2661, fact2662, fact2663, fact2664, fact2665, fact2666, fact2667,
    fact2668⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1407 : Core.studyRow ((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))) = (fun i ↦
    (947388927 : Nat).testBit i.val) :=
  Core.mk_realises 947388927 (dec_true fact2638) (dec_true fact2639) (dec_true fact2640) (dec_true
    fact2641) (dec_true fact2642) (dec_true fact2643) (dec_true fact2644) (dec_true fact2645)
    (dec_true fact2646) (dec_false fact2647) (dec_false fact2649) (dec_false fact2650) (dec_false
    fact2651) (dec_false fact2652) (dec_false fact2653) (dec_false fact2654) (dec_false fact2655)
    (dec_false fact2656) (dec_false fact2657) (dec_true fact2658) (dec_true fact2659) (dec_true
    fact2660) (dec_true fact2661) (dec_false fact2662) (dec_false fact2663) (dec_false fact2664)
    (dec_false fact2665) (dec_true fact2666) (dec_true fact2667) (dec_true fact2668)

/-- Existence of the indicated topological profile. -/
theorem existsRow1407 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947388927 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) ⊕ (OnePoint (WithDiscreteTopology ℝ))), inferInstance, realises1407⟩
-- 111111111100000000011110000111: double-arrow

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1408 : (T0Space TopologyByExample.DoubleArrow) ∧ (T1Space
    TopologyByExample.DoubleArrow) ∧ (T2Space TopologyByExample.DoubleArrow) ∧ (T25Space
    TopologyByExample.DoubleArrow) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DoubleArrow) ∧ (RegularSpace TopologyByExample.DoubleArrow) ∧
    (CompletelyRegularSpace TopologyByExample.DoubleArrow) ∧ (NormalSpace
    TopologyByExample.DoubleArrow) ∧ (CompletelyNormalSpace TopologyByExample.DoubleArrow) ∧
    (PerfectlyNormalSpace TopologyByExample.DoubleArrow) ∧ (¬(PreconnectedSpace
    TopologyByExample.DoubleArrow)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DoubleArrow)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DoubleArrow)) ∧ (¬(LocallyConnectedSpace TopologyByExample.DoubleArrow)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.DoubleArrow)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.DoubleArrow)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.DoubleArrow)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.DoubleArrow)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.DoubleArrow)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.DoubleArrow) ∧
    (TotallyDisconnectedSpace TopologyByExample.DoubleArrow) ∧ (TotallySeparatedSpace
    TopologyByExample.DoubleArrow) ∧ (ZeroDimensionalSpace TopologyByExample.DoubleArrow) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.DoubleArrow)) ∧ (¬(DiscreteTopology
    TopologyByExample.DoubleArrow)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DoubleArrow)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DoubleArrow)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DoubleArrow) ∧ (CompactSpace TopologyByExample.DoubleArrow) ∧
    (ParacompactSpace TopologyByExample.DoubleArrow) := ⟨fact217, fact168, fact140, fact230,
    fact235, fact144, fact150, fact155, fact2271, fact169, fact2669, fact2670, fact2671, fact189,
    fact2283, fact2286, fact2672, fact2673, fact2674, fact2282, fact185, fact139, fact2675,
    fact2302, fact188, fact187, fact2309, fact1597, fact142, fact1603⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1408 : Core.studyRow (TopologyByExample.DoubleArrow) = (fun i ↦ (947389439 :
    Nat).testBit i.val) :=
  Core.mk_realises 947389439 (dec_true fact217) (dec_true fact168) (dec_true fact140) (dec_true
    fact230) (dec_true fact235) (dec_true fact144) (dec_true fact150) (dec_true fact155) (dec_true
    fact2271) (dec_true fact169) (dec_false fact2669) (dec_false fact2670) (dec_false fact2671)
    (dec_false fact189) (dec_false fact2283) (dec_false fact2286) (dec_false fact2672) (dec_false
    fact2673) (dec_false fact2674) (dec_true fact2282) (dec_true fact185) (dec_true fact139)
    (dec_true fact2675) (dec_false fact2302) (dec_false fact188) (dec_false fact187) (dec_false
    fact2309) (dec_true fact1597) (dec_true fact142) (dec_true fact1603)

/-- Existence of the indicated topological profile. -/
theorem existsRow1408 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947389439 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DoubleArrow), inferInstance, realises1408⟩
-- 100000000000000000000001000111: sum(fort-uncountable, closed-extension(fort-uncountable))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1409 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(T1Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ)))))) ∧ (¬(T2Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧ (¬(T25Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology
    ℝ)))))) ∧ (¬(RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧ (¬(NormalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ)))))) ∧ (¬(CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension
    (OnePoint (WithDiscreteTopology ℝ)))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology
    ℝ)))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(LocallyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(TotallySeparatedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(DiscreteTopology
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ)))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology
    ℝ)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ))
    ⊕ (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ))))) ∧ (CompactSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ))))) := ⟨fact2677,
    fact2679, fact2681, fact2683, fact2685, fact2687, fact2689, fact2698, fact2703, fact2705,
    fact2711, fact2712, fact2713, fact2714, fact2715, fact2717, fact2718, fact2719, fact2710,
    fact2721, fact2723, fact2725, fact2727, fact2709, fact2729, fact2731, fact2733, fact2737,
    fact2707, fact2739⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1409 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.ClosedExtension (OnePoint (WithDiscreteTopology ℝ)))) = (fun i ↦ (947912705
    : Nat).testBit i.val) :=
  Core.mk_realises 947912705 (dec_true fact2677) (dec_false fact2679) (dec_false fact2681)
    (dec_false fact2683) (dec_false fact2685) (dec_false fact2687) (dec_false fact2689) (dec_false
    fact2698) (dec_false fact2703) (dec_false fact2705) (dec_false fact2711) (dec_false fact2712)
    (dec_false fact2713) (dec_false fact2714) (dec_false fact2715) (dec_false fact2717) (dec_false
    fact2718) (dec_false fact2719) (dec_false fact2710) (dec_false fact2721) (dec_false fact2723)
    (dec_false fact2725) (dec_false fact2727) (dec_true fact2709) (dec_false fact2729) (dec_false
    fact2731) (dec_false fact2733) (dec_true fact2737) (dec_true fact2707) (dec_true fact2739)

/-- Existence of the indicated topological profile. -/
theorem existsRow1409 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947912705 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.ClosedExtension (OnePoint
    (WithDiscreteTopology ℝ)))), inferInstance, realises1409⟩
-- 100000010000000000000001000111: sum(fort-uncountable, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1410 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyConnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(DiscreteTopology ((OnePoint (WithDiscreteTopology ℝ))
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros))) := ⟨fact2740, fact2741,
    fact2742, fact2743, fact2744, fact2745, fact2746, fact2747, fact2748, fact2749, fact2751,
    fact2752, fact2753, fact2754, fact2755, fact2756, fact2757, fact2758, fact2759, fact2760,
    fact2761, fact2762, fact2763, fact2764, fact2765, fact2766, fact2767, fact2768, fact2769,
    fact2770⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1410 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (947912833 : Nat).testBit i.val) :=
  Core.mk_realises 947912833 (dec_true fact2740) (dec_false fact2741) (dec_false fact2742)
    (dec_false fact2743) (dec_false fact2744) (dec_false fact2745) (dec_false fact2746) (dec_true
    fact2747) (dec_false fact2748) (dec_false fact2749) (dec_false fact2751) (dec_false fact2752)
    (dec_false fact2753) (dec_false fact2754) (dec_false fact2755) (dec_false fact2756) (dec_false
    fact2757) (dec_false fact2758) (dec_false fact2759) (dec_false fact2760) (dec_false fact2761)
    (dec_false fact2762) (dec_false fact2763) (dec_true fact2764) (dec_false fact2765) (dec_false
    fact2766) (dec_false fact2767) (dec_true fact2768) (dec_true fact2769) (dec_true fact2770)

/-- Existence of the indicated topological profile. -/
theorem existsRow1410 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947912833 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises1410⟩
-- 100000011000000000000001000111: sum(fort-uncountable, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1411 : (T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))) ∧ (¬(T1Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧ (¬(T2Space ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (Prop)))) ∧ (¬(T25Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (Prop)))) ∧ (¬(RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧ (NormalSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(LocallyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (Prop)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))) ∧
    (¬(DiscreteTopology ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (Prop))) ∧ (CompactSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))) ∧ (ParacompactSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop))) := ⟨fact2771, fact2772, fact2773, fact2774,
    fact2775, fact2776, fact2777, fact2778, fact2779, fact2780, fact2782, fact2783, fact2784,
    fact2785, fact2786, fact2787, fact2788, fact2789, fact2790, fact2791, fact2792, fact2793,
    fact2794, fact2795, fact2796, fact2797, fact2798, fact2799, fact2800, fact2801⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1411 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)) = (fun i ↦
    (947913089 : Nat).testBit i.val) :=
  Core.mk_realises 947913089 (dec_true fact2771) (dec_false fact2772) (dec_false fact2773)
    (dec_false fact2774) (dec_false fact2775) (dec_false fact2776) (dec_false fact2777) (dec_true
    fact2778) (dec_true fact2779) (dec_false fact2780) (dec_false fact2782) (dec_false fact2783)
    (dec_false fact2784) (dec_false fact2785) (dec_false fact2786) (dec_false fact2787) (dec_false
    fact2788) (dec_false fact2789) (dec_false fact2790) (dec_false fact2791) (dec_false fact2792)
    (dec_false fact2793) (dec_false fact2794) (dec_true fact2795) (dec_false fact2796) (dec_false
    fact2797) (dec_false fact2798) (dec_true fact2799) (dec_true fact2800) (dec_true fact2801)

/-- Existence of the indicated topological profile. -/
theorem existsRow1411 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947913089 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (Prop)), inferInstance, realises1411⟩
-- 100000010000010000000001000111: sum(finite-discrete, open-extension(khalimsky-omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1413 : (T0Space ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T1Space ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T2Space ((Bool)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T25Space
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(RegularSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(CompletelyRegularSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (NormalSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyNormalSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(PreconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Bool)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TotallyDisconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(ZeroDimensionalSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (TopologyByExample.ScatteredSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (CompactSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧ (ParacompactSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) :=
    ⟨fact2802, fact2803, fact2804, fact2805, fact2806, fact2807, fact2808, fact2809, fact2810,
    fact2811, fact2815, fact2816, fact2817, fact2818, fact2819, fact2820, fact2821, fact2822,
    fact2814, fact2823, fact2824, fact2825, fact2826, fact2813, fact2827, fact2828, fact2829,
    fact2830, fact2812, fact2831⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1413 : Core.studyRow ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) = (fun i ↦ (947921025 : Nat).testBit i.val) :=
  Core.mk_realises 947921025 (dec_true fact2802) (dec_false fact2803) (dec_false fact2804)
    (dec_false fact2805) (dec_false fact2806) (dec_false fact2807) (dec_false fact2808) (dec_true
    fact2809) (dec_false fact2810) (dec_false fact2811) (dec_false fact2815) (dec_false fact2816)
    (dec_false fact2817) (dec_true fact2818) (dec_false fact2819) (dec_false fact2820) (dec_false
    fact2821) (dec_false fact2822) (dec_false fact2814) (dec_false fact2823) (dec_false fact2824)
    (dec_false fact2825) (dec_false fact2826) (dec_true fact2813) (dec_false fact2827) (dec_false
    fact2828) (dec_false fact2829) (dec_true fact2830) (dec_true fact2812) (dec_true fact2831)

/-- Existence of the indicated topological profile. -/
theorem existsRow1413 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947921025 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))),
    inferInstance, realises1413⟩
-- 100000000000011000000001000111: sum(finite-discrete, closed-extension(finite-discrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1414 : (T0Space ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(T1Space
    ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(T2Space ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(T25Space ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(RegularSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(NormalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool)))))
    ∧ (LocallyConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool)))) ∧
    (LocallyPathConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (Bool))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (Bool))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (Bool))))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (Bool))))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (¬(ZeroDimensionalSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (TopologyByExample.ScatteredSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool)))) ∧
    (¬(DiscreteTopology ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (Bool))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (CompactSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (ParacompactSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (Bool)))) := ⟨fact2833, fact2835, fact2837, fact2839,
    fact2841, fact2843, fact2845, fact2850, fact2854, fact2856, fact2860, fact2864, fact2865,
    fact2868, fact2869, fact2871, fact2872, fact2873, fact2863, fact2875, fact2877, fact2879,
    fact2881, fact2862, fact2883, fact2885, fact2887, fact2892, fact2894, fact2896⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1414 : Core.studyRow ((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))) = (fun
    i ↦ (947937281 : Nat).testBit i.val) :=
  Core.mk_realises 947937281 (dec_true fact2833) (dec_false fact2835) (dec_false fact2837)
    (dec_false fact2839) (dec_false fact2841) (dec_false fact2843) (dec_false fact2845) (dec_false
    fact2850) (dec_false fact2854) (dec_false fact2856) (dec_false fact2860) (dec_false fact2864)
    (dec_false fact2865) (dec_true fact2868) (dec_true fact2869) (dec_false fact2871) (dec_false
    fact2872) (dec_false fact2873) (dec_false fact2863) (dec_false fact2875) (dec_false fact2877)
    (dec_false fact2879) (dec_false fact2881) (dec_true fact2862) (dec_false fact2883) (dec_false
    fact2885) (dec_false fact2887) (dec_true fact2892) (dec_true fact2894) (dec_true fact2896)

/-- Existence of the indicated topological profile. -/
theorem existsRow1414 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947937281 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.ClosedExtension (Bool))), inferInstance, realises1414⟩
-- 100000000010000011100001000111: dispersion-tail-one-point-nat

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1428 : (T0Space TopologyByExample.DispersionTailOnePointNat) ∧ (¬(T1Space
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(T2Space
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(T25Space
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(RegularSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(NormalSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (PreconnectedSpace
    TopologyByExample.DispersionTailOnePointNat) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailOnePointNat)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionTailOnePointNat) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionTailOnePointNat) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailOnePointNat) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.DispersionTailOnePointNat))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.DispersionTailOnePointNat)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.DispersionTailOnePointNat)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.DispersionTailOnePointNat)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.DispersionTailOnePointNat) ∧
    (¬(DiscreteTopology TopologyByExample.DispersionTailOnePointNat)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.DispersionTailOnePointNat)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.DispersionTailOnePointNat)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.DispersionTailOnePointNat) ∧
    (CompactSpace TopologyByExample.DispersionTailOnePointNat) ∧ (ParacompactSpace
    TopologyByExample.DispersionTailOnePointNat) := ⟨fact2054, fact2065, fact2069, fact2071,
    fact2073, fact2078, fact2077, fact2068, fact2082, fact2084, fact2059, fact2062, fact2063,
    fact2089, fact2091, fact2093, fact2897, fact2060, fact2058, fact2099, fact2102, fact2104,
    fact2106, fact2053, fact2101, fact2110, fact2112, fact2116, fact2052, fact2119⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1428 : Core.studyRow (TopologyByExample.DispersionTailOnePointNat) = (fun i ↦
    (948372481 : Nat).testBit i.val) :=
  Core.mk_realises 948372481 (dec_true fact2054) (dec_false fact2065) (dec_false fact2069)
    (dec_false fact2071) (dec_false fact2073) (dec_false fact2078) (dec_false fact2077) (dec_false
    fact2068) (dec_false fact2082) (dec_false fact2084) (dec_true fact2059) (dec_false fact2062)
    (dec_false fact2063) (dec_false fact2089) (dec_false fact2091) (dec_false fact2093) (dec_true
    fact2897) (dec_true fact2060) (dec_true fact2058) (dec_false fact2099) (dec_false fact2102)
    (dec_false fact2104) (dec_false fact2106) (dec_true fact2053) (dec_false fact2101) (dec_false
    fact2110) (dec_false fact2112) (dec_true fact2116) (dec_true fact2052) (dec_true fact2119)

/-- Existence of the indicated topological profile. -/
theorem existsRow1428 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948372481 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DispersionTailOnePointNat), inferInstance, realises1428⟩
-- 100000000011011011100001000111: closed-extension(finite-discrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1431 : (T0Space (TopologyByExample.ClosedExtension (Bool))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (Bool)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension (Bool)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension (Bool)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (Bool))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (Bool))) ∧ (CompactSpace (TopologyByExample.ClosedExtension
    (Bool))) ∧ (ParacompactSpace (TopologyByExample.ClosedExtension (Bool))) := ⟨fact2832,
    fact2834, fact2836, fact2838, fact2840, fact2842, fact2844, fact2849, fact2853, fact2855,
    fact2899, fact2898, fact2900, fact2867, fact2866, fact2870, fact2902, fact2901, fact2847,
    fact2874, fact2876, fact2878, fact2880, fact2861, fact2882, fact2884, fact2886, fact2891,
    fact2893, fact2895⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1431 : Core.studyRow (TopologyByExample.ClosedExtension (Bool)) = (fun i ↦
    (948399105 : Nat).testBit i.val) :=
  Core.mk_realises 948399105 (dec_true fact2832) (dec_false fact2834) (dec_false fact2836)
    (dec_false fact2838) (dec_false fact2840) (dec_false fact2842) (dec_false fact2844) (dec_false
    fact2849) (dec_false fact2853) (dec_false fact2855) (dec_true fact2899) (dec_true fact2898)
    (dec_false fact2900) (dec_true fact2867) (dec_true fact2866) (dec_false fact2870) (dec_true
    fact2902) (dec_true fact2901) (dec_true fact2847) (dec_false fact2874) (dec_false fact2876)
    (dec_false fact2878) (dec_false fact2880) (dec_true fact2861) (dec_false fact2882) (dec_false
    fact2884) (dec_false fact2886) (dec_true fact2891) (dec_true fact2893) (dec_true fact2895)

/-- Existence of the indicated topological profile. -/
theorem existsRow1431 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948399105 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (Bool)), inferInstance, realises1431⟩
-- 111111111000000000011111000111: fort-uncountable

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1435 : (T0Space (OnePoint (WithDiscreteTopology ℝ))) ∧ (T1Space (OnePoint
    (WithDiscreteTopology ℝ))) ∧ (T2Space (OnePoint (WithDiscreteTopology ℝ))) ∧ (T25Space
    (OnePoint (WithDiscreteTopology ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace (OnePoint
    (WithDiscreteTopology ℝ))) ∧ (RegularSpace (OnePoint (WithDiscreteTopology ℝ))) ∧
    (CompletelyRegularSpace (OnePoint (WithDiscreteTopology ℝ))) ∧ (NormalSpace (OnePoint
    (WithDiscreteTopology ℝ))) ∧ (CompletelyNormalSpace (OnePoint (WithDiscreteTopology ℝ))) ∧
    (¬(PerfectlyNormalSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(PreconnectedSpace (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (¬(LocallyConnectedSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(LocallyPathConnectedSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (OnePoint (WithDiscreteTopology ℝ))) ∧
    (TotallyDisconnectedSpace (OnePoint (WithDiscreteTopology ℝ))) ∧ (TotallySeparatedSpace
    (OnePoint (WithDiscreteTopology ℝ))) ∧ (ZeroDimensionalSpace (OnePoint (WithDiscreteTopology
    ℝ))) ∧ (TopologyByExample.ScatteredSpace (OnePoint (WithDiscreteTopology ℝ))) ∧
    (¬(DiscreteTopology (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace (OnePoint
    (WithDiscreteTopology ℝ))) ∧ (CompactSpace (OnePoint (WithDiscreteTopology ℝ))) ∧
    (ParacompactSpace (OnePoint (WithDiscreteTopology ℝ))) := ⟨Shared00.fact302, Shared00.fact301,
    Shared00.fact300, Shared00.fact316, Shared00.fact303, Shared00.fact311, Shared00.fact294,
    Shared00.fact308, Shared00.fact292, Shared00.fact310, fact1996, fact1999, fact1998,
    Shared00.fact306, Shared00.fact307, Shared00.fact305, fact2903, fact2904, fact2010,
    Shared00.fact314, Shared00.fact313, Shared00.fact315, Shared00.fact293, Shared00.fact304,
    Shared00.fact298, Shared00.fact290, Shared00.fact291, Shared00.fact297, Shared00.fact289,
    Shared00.fact309⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1435 : Core.studyRow (OnePoint (WithDiscreteTopology ℝ)) = (fun i ↦ (955777535 :
    Nat).testBit i.val) :=
  Core.mk_realises 955777535 (dec_true Shared00.fact302) (dec_true Shared00.fact301) (dec_true
    Shared00.fact300) (dec_true Shared00.fact316) (dec_true Shared00.fact303) (dec_true
    Shared00.fact311) (dec_true Shared00.fact294) (dec_true Shared00.fact308) (dec_true
    Shared00.fact292) (dec_false Shared00.fact310) (dec_false fact1996) (dec_false fact1999)
    (dec_false fact1998) (dec_false Shared00.fact306) (dec_false Shared00.fact307) (dec_false
    Shared00.fact305) (dec_false fact2903) (dec_false fact2904) (dec_false fact2010) (dec_true
    Shared00.fact314) (dec_true Shared00.fact313) (dec_true Shared00.fact315) (dec_true
    Shared00.fact293) (dec_true Shared00.fact304) (dec_false Shared00.fact298) (dec_false
    Shared00.fact290) (dec_false Shared00.fact291) (dec_true Shared00.fact297) (dec_true
    Shared00.fact289) (dec_true Shared00.fact309)

/-- Existence of the indicated topological profile. -/
theorem existsRow1435 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (955777535 : Nat).testBit i.val) :=
  ⟨(OnePoint (WithDiscreteTopology ℝ)), inferInstance, realises1435⟩
-- 111111111100011100011111111111: finite-discrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1445 : (T0Space Bool) ∧ (T1Space Bool) ∧ (T2Space Bool) ∧ (T25Space Bool) ∧
    (TopologyByExample.FunctionallyHausdorffSpace Bool) ∧ (RegularSpace Bool) ∧
    (CompletelyRegularSpace Bool) ∧ (NormalSpace Bool) ∧ (CompletelyNormalSpace Bool) ∧
    (PerfectlyNormalSpace Bool) ∧ (¬(PreconnectedSpace Bool)) ∧
    (¬(TopologyByExample.PathPreconnectedSpace Bool)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    Bool)) ∧ (LocallyConnectedSpace Bool) ∧ (LocallyPathConnectedSpace Bool) ∧
    (TopologyByExample.LocallyArcConnectedSpace Bool) ∧ (¬(TopologyByExample.BiconnectedSpace
    Bool)) ∧ (¬(TopologyByExample.HasDispersionPoint Bool)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace Bool)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace Bool) ∧ (TotallyDisconnectedSpace Bool) ∧
    (TotallySeparatedSpace Bool) ∧ (ZeroDimensionalSpace Bool) ∧ (TopologyByExample.ScatteredSpace
    Bool) ∧ (DiscreteTopology Bool) ∧ (TopologicalSpace.MetrizableSpace Bool) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace Bool) ∧
    (TopologyByExample.CountablyMetacompactSpace Bool) ∧ (CompactSpace Bool) ∧ (ParacompactSpace
    Bool) := ⟨Shared01.fact860, Shared01.fact828, Shared01.fact827, Shared01.fact875,
    Shared01.fact848, Shared01.fact852, Shared01.fact838, Shared00.fact283, Shared00.fact274,
    fact2433, Shared01.fact846, Shared00.fact38, fact553, Shared00.fact281, Shared00.fact282,
    Shared00.fact280, fact2905, fact2906, Shared00.fact80, Shared01.fact870, Shared01.fact867,
    Shared01.fact847, Shared01.fact837, Shared01.fact859, Shared01.fact825, Shared01.fact826,
    Shared00.fact272, Shared00.fact277, Shared01.fact842, Shared00.fact284⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1445 : Core.studyRow (Bool) = (fun i ↦ (1073275903 : Nat).testBit i.val) :=
  Core.mk_realises 1073275903 (dec_true Shared01.fact860) (dec_true Shared01.fact828) (dec_true
    Shared01.fact827) (dec_true Shared01.fact875) (dec_true Shared01.fact848) (dec_true
    Shared01.fact852) (dec_true Shared01.fact838) (dec_true Shared00.fact283) (dec_true
    Shared00.fact274) (dec_true fact2433) (dec_false Shared01.fact846) (dec_false Shared00.fact38)
    (dec_false fact553) (dec_true Shared00.fact281) (dec_true Shared00.fact282) (dec_true
    Shared00.fact280) (dec_false fact2905) (dec_false fact2906) (dec_false Shared00.fact80)
    (dec_true Shared01.fact870) (dec_true Shared01.fact867) (dec_true Shared01.fact847) (dec_true
    Shared01.fact837) (dec_true Shared01.fact859) (dec_true Shared01.fact825) (dec_true
    Shared01.fact826) (dec_true Shared00.fact272) (dec_true Shared00.fact277) (dec_true
    Shared01.fact842) (dec_true Shared00.fact284)

/-- Existence of the indicated topological profile. -/
theorem existsRow1445 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1073275903 : Nat).testBit i.val) :=
  ⟨(Bool), inferInstance, realises1445⟩
-- 111111111111111110111111111111: empty-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1446 : (T0Space Empty) ∧ (T1Space Empty) ∧ (T2Space Empty) ∧ (T25Space Empty) ∧
    (TopologyByExample.FunctionallyHausdorffSpace Empty) ∧ (RegularSpace Empty) ∧
    (CompletelyRegularSpace Empty) ∧ (NormalSpace Empty) ∧ (CompletelyNormalSpace Empty) ∧
    (PerfectlyNormalSpace Empty) ∧ (PreconnectedSpace Empty) ∧
    (TopologyByExample.PathPreconnectedSpace Empty) ∧ (TopologyByExample.ArcConnectedSpace Empty) ∧
    (LocallyConnectedSpace Empty) ∧ (LocallyPathConnectedSpace Empty) ∧
    (TopologyByExample.LocallyArcConnectedSpace Empty) ∧ (TopologyByExample.BiconnectedSpace Empty)
    ∧ (¬(TopologyByExample.HasDispersionPoint Empty)) ∧ (TopologyByExample.StronglyConnectedSpace
    Empty) ∧ (TopologyByExample.TotallyPathDisconnectedSpace Empty) ∧ (TotallyDisconnectedSpace
    Empty) ∧ (TotallySeparatedSpace Empty) ∧ (ZeroDimensionalSpace Empty) ∧
    (TopologyByExample.ScatteredSpace Empty) ∧ (DiscreteTopology Empty) ∧
    (TopologicalSpace.MetrizableSpace Empty) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace Empty)
    ∧ (TopologyByExample.CountablyMetacompactSpace Empty) ∧ (CompactSpace Empty) ∧
    (ParacompactSpace Empty) := ⟨fact2908, fact2911, fact2910, fact2916, fact2917, fact2919,
    fact2918, fact2923, fact2926, fact2925, fact2928, fact2930, fact2929, fact2924, fact2931,
    fact2933, fact2927, fact2934, fact2935, fact2937, fact2940, fact2915, fact2914, fact2941,
    fact2932, fact2942, fact2943, fact2945, fact2947, fact2948⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1446 : Core.studyRow (Empty) = (fun i ↦ (1073610751 : Nat).testBit i.val) :=
  Core.mk_realises 1073610751 (dec_true fact2908) (dec_true fact2911) (dec_true fact2910) (dec_true
    fact2916) (dec_true fact2917) (dec_true fact2919) (dec_true fact2918) (dec_true fact2923)
    (dec_true fact2926) (dec_true fact2925) (dec_true fact2928) (dec_true fact2930) (dec_true
    fact2929) (dec_true fact2924) (dec_true fact2931) (dec_true fact2933) (dec_true fact2927)
    (dec_false fact2934) (dec_true fact2935) (dec_true fact2937) (dec_true fact2940) (dec_true
    fact2915) (dec_true fact2914) (dec_true fact2941) (dec_true fact2932) (dec_true fact2942)
    (dec_true fact2943) (dec_true fact2945) (dec_true fact2947) (dec_true fact2948)

/-- Existence of the indicated topological profile. -/
theorem existsRow1446 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1073610751 : Nat).testBit i.val) :=
  ⟨(Empty), inferInstance, realises1446⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04
