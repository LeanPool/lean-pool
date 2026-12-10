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
public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeIrregularLatticeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohn
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohnRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeUnit
public import LeanPool.TopologyByExample.Spaces.DeletedCorkscrewBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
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
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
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
import LeanPool.TopologyByExample.Theorems.SquareConeArcs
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness379 : (T0Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (RegularSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (¬(NormalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(CompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)))) :=
    ⟨fact1087, fact1088, fact1089, fact1090, fact1091, fact1092, fact1093, fact1094, fact1095,
    fact1096, fact1099, fact1100, fact1101, fact1102, fact1103, fact1104, fact1105, fact1106,
    fact1107, fact1108, fact1109, fact1110, fact1111, fact1112, fact1113, fact1114, fact1115,
    fact1116, fact1117, fact1118⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises379 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.NaturalsContinuumPower)) = (fun i ↦ (3670143 : Nat).testBit i.val) :=
  Core.mk_realises 3670143 (dec_true fact1087) (dec_true fact1088) (dec_true fact1089) (dec_true
    fact1090) (dec_true fact1091) (dec_true fact1092) (dec_true fact1093) (dec_false fact1094)
    (dec_false fact1095) (dec_false fact1096) (dec_false fact1099) (dec_false fact1100) (dec_false
    fact1101) (dec_false fact1102) (dec_false fact1103) (dec_false fact1104) (dec_false fact1105)
    (dec_false fact1106) (dec_false fact1107) (dec_true fact1108) (dec_true fact1109) (dec_true
    fact1110) (dec_false fact1111) (dec_false fact1112) (dec_false fact1113) (dec_false fact1114)
    (dec_false fact1115) (dec_false fact1116) (dec_false fact1117) (dec_false fact1118)

/-- Existence of the indicated topological profile. -/
theorem existsRow379 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (3670143 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.NaturalsContinuumPower)), inferInstance,
    realises379⟩
-- 111111110000000000011100000000: sum(complete-erdos-space, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness380 : (T0Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (TotallySeparatedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)))) := ⟨fact1119,
    fact1120, fact1121, fact1122, fact1123, fact1124, fact1125, fact1126, fact1127, fact1128,
    fact1130, fact1131, fact1132, fact1133, fact1134, fact1135, fact1136, fact1137, fact1138,
    fact1139, fact1140, fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147,
    fact1148, fact1149⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises380 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (3670271 : Nat).testBit i.val) :=
  Core.mk_realises 3670271 (dec_true fact1119) (dec_true fact1120) (dec_true fact1121) (dec_true
    fact1122) (dec_true fact1123) (dec_true fact1124) (dec_true fact1125) (dec_true fact1126)
    (dec_false fact1127) (dec_false fact1128) (dec_false fact1130) (dec_false fact1131) (dec_false
    fact1132) (dec_false fact1133) (dec_false fact1134) (dec_false fact1135) (dec_false fact1136)
    (dec_false fact1137) (dec_false fact1138) (dec_true fact1139) (dec_true fact1140) (dec_true
    fact1141) (dec_false fact1142) (dec_false fact1143) (dec_false fact1144) (dec_false fact1145)
    (dec_false fact1146) (dec_false fact1147) (dec_false fact1148) (dec_false fact1149)

/-- Existence of the indicated topological profile. -/
theorem existsRow380 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (3670271 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises380⟩
-- 100000000000011000000001000000: sum(discrete-naturals, closed-extension(discrete-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness395 : (T0Space ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ)))) ∧ (¬(T1Space ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(T2Space ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(T25Space ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(RegularSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(CompletelyRegularSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(NormalSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(CompletelyNormalSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(PerfectlyNormalSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(PreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ)))) ∧ (LocallyPathConnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ)
    ⊕ (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TotallyDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(ZeroDimensionalSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (TopologyByExample.ScatteredSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ)))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕
    (TopologyByExample.ClosedExtension (ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (TopologyByExample.ClosedExtension
    (ℕ))))) ∧ (¬(CompactSpace ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))))) ∧
    (¬(ParacompactSpace ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))))) := ⟨fact1151, fact1154,
    fact1156, fact1158, fact1160, fact1162, fact1164, fact1169, fact1173, fact1175, fact1179,
    fact1183, fact1184, fact1187, fact1188, fact1190, fact1191, fact1192, fact1182, fact1194,
    fact1196, fact1198, fact1200, fact1181, fact1202, fact1204, fact1206, fact1211, fact1213,
    fact1216⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises395 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))) = (fun i ↦
    (8413185 : Nat).testBit i.val) :=
  Core.mk_realises 8413185 (dec_true fact1151) (dec_false fact1154) (dec_false fact1156) (dec_false
    fact1158) (dec_false fact1160) (dec_false fact1162) (dec_false fact1164) (dec_false fact1169)
    (dec_false fact1173) (dec_false fact1175) (dec_false fact1179) (dec_false fact1183) (dec_false
    fact1184) (dec_true fact1187) (dec_true fact1188) (dec_false fact1190) (dec_false fact1191)
    (dec_false fact1192) (dec_false fact1182) (dec_false fact1194) (dec_false fact1196) (dec_false
    fact1198) (dec_false fact1200) (dec_true fact1181) (dec_false fact1202) (dec_false fact1204)
    (dec_false fact1206) (dec_false fact1211) (dec_false fact1213) (dec_false fact1216)

/-- Existence of the indicated topological profile. -/
theorem existsRow395 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8413185 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.ClosedExtension (ℕ))), inferInstance, realises395⟩
-- 111111000000010000000000000100: sum(unit-interval, deleted-corkscrew-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness508 : (T0Space ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T1Space ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompletelyRegularSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(NormalSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval)
    ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PreconnectedSpace ((unitInterval)
    ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (LocallyConnectedSpace ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval)
    ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) := ⟨fact1217, fact1218, fact1219,
    fact1220, fact1221, fact1222, fact1223, fact1224, fact1225, fact1226, fact1228, fact1229,
    fact1230, fact1231, fact1232, fact1233, fact1234, fact1236, fact1237, fact1235, fact1238,
    fact1239, fact1240, fact1241, fact1242, fact1243, fact1244, fact1246, fact1247, fact1248⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises508 : Core.studyRow ((unitInterval) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) = (fun i ↦ (134225983 : Nat).testBit i.val)
    :=
  Core.mk_realises 134225983 (dec_true fact1217) (dec_true fact1218) (dec_true fact1219) (dec_true
    fact1220) (dec_true fact1221) (dec_true fact1222) (dec_false fact1223) (dec_false fact1224)
    (dec_false fact1225) (dec_false fact1226) (dec_false fact1228) (dec_false fact1229) (dec_false
    fact1230) (dec_true fact1231) (dec_false fact1232) (dec_false fact1233) (dec_false fact1234)
    (dec_false fact1236) (dec_false fact1237) (dec_false fact1235) (dec_false fact1238) (dec_false
    fact1239) (dec_false fact1240) (dec_false fact1241) (dec_false fact1242) (dec_false fact1243)
    (dec_false fact1244) (dec_true fact1246) (dec_false fact1247) (dec_false fact1248)

/-- Existence of the indicated topological profile. -/
theorem existsRow508 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225983 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)), inferInstance,
    realises508⟩
-- 111111110000010000000000000100: sum(long-line, cone-lexicographic-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness514 : (T0Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (T1Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (T2Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (T25Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare))) ∧ (RegularSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare))) ∧
    (CompletelyRegularSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (NormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(CompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)))) := ⟨fact1249, fact1250, fact1251, fact1252,
    fact1253, fact1254, fact1255, fact1256, fact1258, fact1260, fact1262, fact1263, fact1264,
    fact1265, fact1266, fact1267, fact1268, fact1270, fact1271, fact1269, fact1274, fact1276,
    fact1277, fact1280, fact1282, fact1284, fact1286, fact1290, fact1291, fact1292⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises514 : Core.studyRow ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.ConeLexicographicSquare)) = (fun i ↦ (134226175 : Nat).testBit i.val) :=
  Core.mk_realises 134226175 (dec_true fact1249) (dec_true fact1250) (dec_true fact1251) (dec_true
    fact1252) (dec_true fact1253) (dec_true fact1254) (dec_true fact1255) (dec_true fact1256)
    (dec_false fact1258) (dec_false fact1260) (dec_false fact1262) (dec_false fact1263) (dec_false
    fact1264) (dec_true fact1265) (dec_false fact1266) (dec_false fact1267) (dec_false fact1268)
    (dec_false fact1270) (dec_false fact1271) (dec_false fact1269) (dec_false fact1274) (dec_false
    fact1276) (dec_false fact1277) (dec_false fact1280) (dec_false fact1282) (dec_false fact1284)
    (dec_false fact1286) (dec_true fact1290) (dec_false fact1291) (dec_false fact1292)

/-- Existence of the indicated topological profile. -/
theorem existsRow514 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226175 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLine) ⊕ (TopologyByExample.ConeLexicographicSquare)), inferInstance,
    realises514⟩
-- 111111000010010000000000000100: wedge(unit-interval, deleted-corkscrew-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness529 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) := ⟨fact1293, fact1294, fact1295,
    fact1296, fact1297, fact1298, fact1299, fact1300, fact1301, fact1302, fact1303, fact1304,
    fact1305, fact1306, fact1307, fact1308, fact1310, fact1311, fact1312, fact1313, fact1314,
    fact1315, fact1316, fact1317, fact1318, fact1319, fact1320, fact1321, fact1322, fact1323⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises529 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) = (fun i ↦ (134227007 : Nat).testBit i.val)
    :=
  Core.mk_realises 134227007 (dec_true fact1293) (dec_true fact1294) (dec_true fact1295) (dec_true
    fact1296) (dec_true fact1297) (dec_true fact1298) (dec_false fact1299) (dec_false fact1300)
    (dec_false fact1301) (dec_false fact1302) (dec_true fact1303) (dec_false fact1304) (dec_false
    fact1305) (dec_true fact1306) (dec_false fact1307) (dec_false fact1308) (dec_false fact1310)
    (dec_false fact1311) (dec_false fact1312) (dec_false fact1313) (dec_false fact1314) (dec_false
    fact1315) (dec_false fact1316) (dec_false fact1317) (dec_false fact1318) (dec_false fact1319)
    (dec_false fact1320) (dec_true fact1321) (dec_false fact1322) (dec_false fact1323)

/-- Existence of the indicated topological profile. -/
theorem existsRow529 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227007 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)), inferInstance, realises529⟩
-- 000001110011010000000000000100: wedge( long-line, indiscrete-tail-blowup(
--   cone-lexicographic-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness549 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))))) :=
    ⟨fact1326, fact1328, fact1332, fact1334, fact1336, fact1338, fact1340, fact1342, fact1344,
    fact1346, fact1348, fact1349, fact1350, fact1352, fact1354, fact1356, fact1360, fact1361,
    fact1363, fact1365, fact1367, fact1369, fact1371, fact1373, fact1375, fact1377, fact1379,
    fact1381, fact1382, fact1383⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises549 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))) = (fun i ↦ (134229216 : Nat).testBit i.val) :=
  Core.mk_realises 134229216 (dec_false fact1326) (dec_false fact1328) (dec_false fact1332)
    (dec_false fact1334) (dec_false fact1336) (dec_true fact1338) (dec_true fact1340) (dec_true
    fact1342) (dec_false fact1344) (dec_false fact1346) (dec_true fact1348) (dec_true fact1349)
    (dec_false fact1350) (dec_true fact1352) (dec_false fact1354) (dec_false fact1356) (dec_false
    fact1360) (dec_false fact1361) (dec_false fact1363) (dec_false fact1365) (dec_false fact1367)
    (dec_false fact1369) (dec_false fact1371) (dec_false fact1373) (dec_false fact1375) (dec_false
    fact1377) (dec_false fact1379) (dec_true fact1381) (dec_false fact1382) (dec_false fact1383)

/-- Existence of the indicated topological profile. -/
theorem existsRow549 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229216 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))),
    inferInstance, realises549⟩
-- 111111000011110000000000000100: uniform-cone(deleted-corkscrew-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness562 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) := ⟨fact1384, fact1385, fact1386,
    fact1387, fact1388, fact1389, fact1390, fact1391, fact1392, fact1393, fact1395, fact1394,
    fact1396, fact1397, fact1398, fact1399, fact1400, fact1401, fact1402, fact1404, fact1407,
    fact1408, fact1409, fact1410, fact1406, fact1405, fact1411, fact1412, fact1413, fact1414⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises562 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)) = (fun i ↦ (134233151 : Nat).testBit i.val)
    :=
  Core.mk_realises 134233151 (dec_true fact1384) (dec_true fact1385) (dec_true fact1386) (dec_true
    fact1387) (dec_true fact1388) (dec_true fact1389) (dec_false fact1390) (dec_false fact1391)
    (dec_false fact1392) (dec_false fact1393) (dec_true fact1395) (dec_true fact1394) (dec_true
    fact1396) (dec_true fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false fact1400)
    (dec_false fact1401) (dec_false fact1402) (dec_false fact1404) (dec_false fact1407) (dec_false
    fact1408) (dec_false fact1409) (dec_false fact1410) (dec_false fact1406) (dec_false fact1405)
    (dec_false fact1411) (dec_true fact1412) (dec_false fact1413) (dec_false fact1414)

/-- Existence of the indicated topological profile. -/
theorem existsRow562 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233151 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.DeletedCorkscrewBernsteinSpace)),
    inferInstance, realises562⟩
-- 000001110011110000000000000100: wedge( long-line, indiscrete-loop-blowup(
--   cone-lexicographic-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness567 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))))) :=
    ⟨fact1417, fact1419, fact1421, fact1423, fact1425, fact1427, fact1429, fact1431, fact1433,
    fact1435, fact1437, fact1439, fact1441, fact1443, fact1445, fact1447, fact1450, fact1451,
    fact1453, fact1455, fact1457, fact1459, fact1461, fact1463, fact1465, fact1467, fact1469,
    fact1471, fact1472, fact1473⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises567 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))) = (fun i ↦ (134233312 : Nat).testBit i.val) :=
  Core.mk_realises 134233312 (dec_false fact1417) (dec_false fact1419) (dec_false fact1421)
    (dec_false fact1423) (dec_false fact1425) (dec_true fact1427) (dec_true fact1429) (dec_true
    fact1431) (dec_false fact1433) (dec_false fact1435) (dec_true fact1437) (dec_true fact1439)
    (dec_true fact1441) (dec_true fact1443) (dec_false fact1445) (dec_false fact1447) (dec_false
    fact1450) (dec_false fact1451) (dec_false fact1453) (dec_false fact1455) (dec_false fact1457)
    (dec_false fact1459) (dec_false fact1461) (dec_false fact1463) (dec_false fact1465) (dec_false
    fact1467) (dec_false fact1469) (dec_true fact1471) (dec_false fact1472) (dec_false fact1473)

/-- Existence of the indicated topological profile. -/
theorem existsRow567 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233312 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))),
    inferInstance, realises567⟩
-- 000001110000011000000000000100: indiscrete-loop-blowup(sum(continuum-cube, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness582 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))))) := ⟨fact1475, fact1476,
    fact1480, fact1481, fact1482, fact1484, fact1486, fact1488, fact1490, fact1492, fact1495,
    fact1497, fact1499, fact1501, fact1478, fact1479, fact1502, fact1503, fact1504, fact1505,
    fact1506, fact1507, fact1508, fact1509, fact1510, fact1511, fact1512, fact1514, fact1516,
    fact1518⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises582 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))) = (fun i ↦ (134242528 :
    Nat).testBit i.val) :=
  Core.mk_realises 134242528 (dec_false fact1475) (dec_false fact1476) (dec_false fact1480)
    (dec_false fact1481) (dec_false fact1482) (dec_true fact1484) (dec_true fact1486) (dec_true
    fact1488) (dec_false fact1490) (dec_false fact1492) (dec_false fact1495) (dec_false fact1497)
    (dec_false fact1499) (dec_true fact1501) (dec_true fact1478) (dec_false fact1479) (dec_false
    fact1502) (dec_false fact1503) (dec_false fact1504) (dec_false fact1505) (dec_false fact1506)
    (dec_false fact1507) (dec_false fact1508) (dec_false fact1509) (dec_false fact1510) (dec_false
    fact1511) (dec_false fact1512) (dec_true fact1514) (dec_false fact1516) (dec_false fact1518)

/-- Existence of the indicated topological profile. -/
theorem existsRow582 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242528 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))), inferInstance, realises582⟩
-- 111111000000011100000000000100: sum(unit-interval, deleted-bernstein-niemytzki-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness619 : (T0Space ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (T1Space ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (¬(CompletelyRegularSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(NormalSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(PerfectlyNormalSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (LocallyConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧
    (LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TotallySeparatedSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) ∧ (¬(ParacompactSpace
    ((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))) := ⟨fact1519,
    fact1520, fact1521, fact1522, fact1523, fact1524, fact1525, fact1526, fact1527, fact1528,
    fact1529, fact1530, fact1531, fact1532, fact1533, fact1534, fact1535, fact1537, fact1538,
    fact1536, fact1539, fact1540, fact1541, fact1542, fact1543, fact1544, fact1545, fact1547,
    fact1548, fact1549⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises619 : Core.studyRow ((unitInterval) ⊕
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) = (fun i ↦ (134275135 : Nat).testBit
    i.val) :=
  Core.mk_realises 134275135 (dec_true fact1519) (dec_true fact1520) (dec_true fact1521) (dec_true
    fact1522) (dec_true fact1523) (dec_true fact1524) (dec_false fact1525) (dec_false fact1526)
    (dec_false fact1527) (dec_false fact1528) (dec_false fact1529) (dec_false fact1530) (dec_false
    fact1531) (dec_true fact1532) (dec_true fact1533) (dec_true fact1534) (dec_false fact1535)
    (dec_false fact1537) (dec_false fact1538) (dec_false fact1536) (dec_false fact1539) (dec_false
    fact1540) (dec_false fact1541) (dec_false fact1542) (dec_false fact1543) (dec_false fact1544)
    (dec_false fact1545) (dec_true fact1547) (dec_false fact1548) (dec_false fact1549)

/-- Existence of the indicated topological profile. -/
theorem existsRow619 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275135 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)), inferInstance,
    realises619⟩
-- 111111110000011100000000000100: sum(continuum-cube, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness625 : (T0Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))
    ∧ (T1Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))) ∧ (T2Space
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))) ∧ (T25Space
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.LongLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)))) := ⟨fact1550, fact1551, fact1552, fact1553, fact1554, fact1483,
    fact1485, fact1487, fact1489, fact1491, fact1494, fact1496, fact1498, fact1500, fact1477,
    fact1555, fact1556, fact1558, fact1559, fact1557, fact1560, fact1561, fact1562, fact1563,
    fact1564, fact1565, fact1566, fact1513, fact1515, fact1517⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises625 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.LongLine)) = (fun i ↦ (134275327 : Nat).testBit i.val) :=
  Core.mk_realises 134275327 (dec_true fact1550) (dec_true fact1551) (dec_true fact1552) (dec_true
    fact1553) (dec_true fact1554) (dec_true fact1483) (dec_true fact1485) (dec_true fact1487)
    (dec_false fact1489) (dec_false fact1491) (dec_false fact1494) (dec_false fact1496) (dec_false
    fact1498) (dec_true fact1500) (dec_true fact1477) (dec_true fact1555) (dec_false fact1556)
    (dec_false fact1558) (dec_false fact1559) (dec_false fact1557) (dec_false fact1560) (dec_false
    fact1561) (dec_false fact1562) (dec_false fact1563) (dec_false fact1564) (dec_false fact1565)
    (dec_false fact1566) (dec_true fact1513) (dec_false fact1515) (dec_false fact1517)

/-- Existence of the indicated topological profile. -/
theorem existsRow625 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275327 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.LongLine)), inferInstance, realises625⟩
-- 000001000011111100000000000100: product(deleted-bernstein-niemytzki-corkscrew, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness641 : (¬(T0Space ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (RegularSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool
    ⊤))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤))) ∧
    (¬(CompactSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool
    ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)))) := ⟨fact1567, fact1568, fact1569, fact1570, fact1571, fact1572,
    fact1573, fact1574, fact1575, fact1576, fact1577, fact1578, fact1579, fact1580, fact1581,
    fact1582, fact1583, fact1584, fact1585, fact1586, fact1587, fact1588, fact1589, fact1590,
    fact1591, fact1592, fact1593, fact1594, fact1595, fact1596⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises641 : Core.studyRow ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (134282272 : Nat).testBit i.val) :=
  Core.mk_realises 134282272 (dec_false fact1567) (dec_false fact1568) (dec_false fact1569)
    (dec_false fact1570) (dec_false fact1571) (dec_true fact1572) (dec_false fact1573) (dec_false
    fact1574) (dec_false fact1575) (dec_false fact1576) (dec_true fact1577) (dec_true fact1578)
    (dec_true fact1579) (dec_true fact1580) (dec_true fact1581) (dec_true fact1582) (dec_false
    fact1583) (dec_false fact1584) (dec_false fact1585) (dec_false fact1586) (dec_false fact1587)
    (dec_false fact1588) (dec_false fact1589) (dec_false fact1590) (dec_false fact1591) (dec_false
    fact1592) (dec_false fact1593) (dec_true fact1594) (dec_false fact1595) (dec_false fact1596)

/-- Existence of the indicated topological profile. -/
theorem existsRow641 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282272 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) × (WithTopology Bool ⊤)),
    inferInstance, realises641⟩
-- 111111000011111100000000000100: deleted-bernstein-niemytzki-corkscrew

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness643 : (T0Space TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (T1Space
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (T2Space
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (T25Space
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (RegularSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(NormalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (PreconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ∧ (TopologyByExample.ArcConnectedSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧
    (LocallyConnectedSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧
    (LocallyPathConnectedSpace TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧
    (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(DiscreteTopology
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ∧ (¬(CompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) ∧ (¬(ParacompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) := ⟨fact274, fact273, fact272, fact282,
    fact281, fact287, fact290, fact293, fact295, fact297, fact320, fact491, fact494, fact306,
    fact305, fact327, fact640, fact641, fact378, fact316, fact321, fact323, fact325, fact328,
    fact315, fact332, fact334, fact1546, fact338, fact331⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises643 : Core.studyRow (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) = (fun
    i ↦ (134282303 : Nat).testBit i.val) :=
  Core.mk_realises 134282303 (dec_true fact274) (dec_true fact273) (dec_true fact272) (dec_true
    fact282) (dec_true fact281) (dec_true fact287) (dec_false fact290) (dec_false fact293)
    (dec_false fact295) (dec_false fact297) (dec_true fact320) (dec_true fact491) (dec_true
    fact494) (dec_true fact306) (dec_true fact305) (dec_true fact327) (dec_false fact640)
    (dec_false fact641) (dec_false fact378) (dec_false fact316) (dec_false fact321) (dec_false
    fact323) (dec_false fact325) (dec_false fact328) (dec_false fact315) (dec_false fact332)
    (dec_false fact334) (dec_true fact1546) (dec_false fact338) (dec_false fact331)

/-- Existence of the indicated topological profile. -/
theorem existsRow643 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282303 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted), inferInstance, realises643⟩
-- 000001000010000000100000000100: product(corkscrew-dispersion-tree, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness664 : (¬(T0Space ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool
    ⊤)))) ∧ (¬(T2Space ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤))))
    ∧ (¬(T25Space ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool
    ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool
    ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool
    ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CorkscrewDispersionTreeUnit)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤))) ∧ (¬(CompactSpace ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.CorkscrewDispersionTreeUnit)
    × (WithTopology Bool ⊤)))) := ⟨fact1598, fact1599, fact1600, fact1601, fact1605, fact1607,
    fact1611, fact1614, fact1616, fact1618, fact1620, fact1624, fact1625, fact1627, fact1629,
    fact1630, fact1631, fact1632, fact1633, fact1634, fact1636, fact1638, fact1640, fact1642,
    fact1644, fact1647, fact1649, fact1651, fact1654, fact1658⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises664 : Core.studyRow ((TopologyByExample.CorkscrewDispersionTreeUnit) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (134480928 : Nat).testBit i.val) :=
  Core.mk_realises 134480928 (dec_false fact1598) (dec_false fact1599) (dec_false fact1600)
    (dec_false fact1601) (dec_false fact1605) (dec_true fact1607) (dec_false fact1611) (dec_false
    fact1614) (dec_false fact1616) (dec_false fact1618) (dec_true fact1620) (dec_false fact1624)
    (dec_false fact1625) (dec_false fact1627) (dec_false fact1629) (dec_false fact1630) (dec_false
    fact1631) (dec_false fact1632) (dec_true fact1633) (dec_false fact1634) (dec_false fact1636)
    (dec_false fact1638) (dec_false fact1640) (dec_false fact1642) (dec_false fact1644) (dec_false
    fact1647) (dec_false fact1649) (dec_true fact1651) (dec_false fact1654) (dec_false fact1658)

/-- Existence of the indicated topological profile. -/
theorem existsRow664 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480928 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CorkscrewDispersionTreeUnit) × (WithTopology Bool ⊤)), inferInstance,
    realises664⟩
-- 111111000000010000010000000100: sum(finite-discrete, deleted-corkscrew-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness768 : (T0Space ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (T1Space ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T2Space ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (T25Space ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (RegularSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(NormalSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))) := ⟨fact1659, fact1660, fact1661,
    fact1662, fact1663, fact1664, fact1665, fact1666, fact1667, fact1668, fact1670, fact1671,
    fact1672, fact1673, fact1674, fact1675, fact1676, fact1677, fact1678, fact1679, fact1680,
    fact1681, fact1682, fact1683, fact1684, fact1685, fact1686, fact1687, fact1688, fact1689⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises768 : Core.studyRow ((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace))
    = (fun i ↦ (134750271 : Nat).testBit i.val) :=
  Core.mk_realises 134750271 (dec_true fact1659) (dec_true fact1660) (dec_true fact1661) (dec_true
    fact1662) (dec_true fact1663) (dec_true fact1664) (dec_false fact1665) (dec_false fact1666)
    (dec_false fact1667) (dec_false fact1668) (dec_false fact1670) (dec_false fact1671) (dec_false
    fact1672) (dec_true fact1673) (dec_false fact1674) (dec_false fact1675) (dec_false fact1676)
    (dec_false fact1677) (dec_false fact1678) (dec_true fact1679) (dec_false fact1680) (dec_false
    fact1681) (dec_false fact1682) (dec_false fact1683) (dec_false fact1684) (dec_false fact1685)
    (dec_false fact1686) (dec_true fact1687) (dec_false fact1688) (dec_false fact1689)

/-- Existence of the indicated topological profile. -/
theorem existsRow768 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750271 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.DeletedCorkscrewBernsteinSpace)), inferInstance, realises768⟩
-- 111111000010010000010000000100: deleted-corkscrew-bernstein-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness778 : (T0Space TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (T1Space
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (T2Space
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (T25Space
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)
    ∧ (RegularSpace TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(NormalSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (PreconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (LocallyConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.DeletedCorkscrewBernsteinSpace))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)
    ∧ (¬(CompactSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)) ∧ (¬(ParacompactSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace)) := ⟨fact825, fact824, fact830, fact829,
    fact828, fact834, fact836, fact839, fact841, fact843, fact862, fact894, fact896, fact850,
    fact854, fact856, fact1693, fact901, fact905, fact823, fact863, fact865, fact867, fact869,
    fact853, fact873, fact875, fact1245, fact878, fact872⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises778 : Core.studyRow (TopologyByExample.DeletedCorkscrewBernsteinSpace) = (fun i ↦
    (134751295 : Nat).testBit i.val) :=
  Core.mk_realises 134751295 (dec_true fact825) (dec_true fact824) (dec_true fact830) (dec_true
    fact829) (dec_true fact828) (dec_true fact834) (dec_false fact836) (dec_false fact839)
    (dec_false fact841) (dec_false fact843) (dec_true fact862) (dec_false fact894) (dec_false
    fact896) (dec_true fact850) (dec_false fact854) (dec_false fact856) (dec_false fact1693)
    (dec_false fact901) (dec_false fact905) (dec_true fact823) (dec_false fact863) (dec_false
    fact865) (dec_false fact867) (dec_false fact869) (dec_false fact853) (dec_false fact873)
    (dec_false fact875) (dec_true fact1245) (dec_false fact878) (dec_false fact872)

/-- Existence of the indicated topological profile. -/
theorem existsRow778 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751295 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DeletedCorkscrewBernsteinSpace), inferInstance, realises778⟩
-- 111101000010000011010000000100: wedge(knaster-kuratowski-fan, corkscrew-dispersion-tree)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness797 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) := ⟨fact1695, fact1696, fact1697, fact1698,
    fact1699, fact1700, fact1701, fact1702, fact1703, fact1704, fact1705, fact1706, fact1709,
    fact1710, fact1711, fact1713, fact1715, fact1714, fact1716, fact1717, fact1718, fact1719,
    fact1720, fact1721, fact1722, fact1723, fact1724, fact1725, fact1726, fact1727⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises797 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeUnit)) =
    (fun i ↦ (134939695 : Nat).testBit i.val) :=
  Core.mk_realises 134939695 (dec_true fact1695) (dec_true fact1696) (dec_true fact1697) (dec_true
    fact1698) (dec_false fact1699) (dec_true fact1700) (dec_false fact1701) (dec_false fact1702)
    (dec_false fact1703) (dec_false fact1704) (dec_true fact1705) (dec_false fact1706) (dec_false
    fact1709) (dec_false fact1710) (dec_false fact1711) (dec_false fact1713) (dec_true fact1715)
    (dec_true fact1714) (dec_false fact1716) (dec_true fact1717) (dec_false fact1718) (dec_false
    fact1719) (dec_false fact1720) (dec_false fact1721) (dec_false fact1722) (dec_false fact1723)
    (dec_false fact1724) (dec_true fact1725) (dec_false fact1726) (dec_false fact1727)

/-- Existence of the indicated topological profile. -/
theorem existsRow797 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939695 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeUnit)), inferInstance, realises797⟩
-- 111101000010000000110000000100: wedge(hewitt-bernstein-tpd, corkscrew-dispersion-tree)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness806 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit))))
    := ⟨fact1728, fact1729, fact1730, fact1731, fact1732, fact1733, fact1734, fact1735, fact1736,
    fact1737, fact1738, fact1739, fact1740, fact1741, fact1742, fact1743, fact1745, fact1746,
    fact1747, fact1748, fact1749, fact1750, fact1751, fact1752, fact1753, fact1754, fact1755,
    fact1756, fact1757, fact1758⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises806 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeUnit)) =
    (fun i ↦ (135005231 : Nat).testBit i.val) :=
  Core.mk_realises 135005231 (dec_true fact1728) (dec_true fact1729) (dec_true fact1730) (dec_true
    fact1731) (dec_false fact1732) (dec_true fact1733) (dec_false fact1734) (dec_false fact1735)
    (dec_false fact1736) (dec_false fact1737) (dec_true fact1738) (dec_false fact1739) (dec_false
    fact1740) (dec_false fact1741) (dec_false fact1742) (dec_false fact1743) (dec_false fact1745)
    (dec_false fact1746) (dec_true fact1747) (dec_true fact1748) (dec_false fact1749) (dec_false
    fact1750) (dec_false fact1751) (dec_false fact1752) (dec_false fact1753) (dec_false fact1754)
    (dec_false fact1755) (dec_true fact1756) (dec_false fact1757) (dec_false fact1758)

/-- Existence of the indicated topological profile. -/
theorem existsRow806 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135005231 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeUnit)), inferInstance, realises806⟩
-- 110000000010000011110000000100: wedge(opc-rationals, corkscrew-dispersion-tree)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness816 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)))) := ⟨fact1759, fact1760, fact1761, fact1762,
    fact1763, fact1764, fact1765, fact1766, fact1767, fact1768, fact1769, fact1770, fact1771,
    fact1772, fact1773, fact1774, fact1776, fact1775, fact1777, fact1778, fact1779, fact1780,
    fact1781, fact1782, fact1783, fact1784, fact1785, fact1786, fact1787, fact1788⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises816 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)) = (fun i ↦ (135201795 : Nat).testBit i.val) :=
  Core.mk_realises 135201795 (dec_true fact1759) (dec_true fact1760) (dec_false fact1761)
    (dec_false fact1762) (dec_false fact1763) (dec_false fact1764) (dec_false fact1765) (dec_false
    fact1766) (dec_false fact1767) (dec_false fact1768) (dec_true fact1769) (dec_false fact1770)
    (dec_false fact1771) (dec_false fact1772) (dec_false fact1773) (dec_false fact1774) (dec_true
    fact1776) (dec_true fact1775) (dec_true fact1777) (dec_true fact1778) (dec_false fact1779)
    (dec_false fact1780) (dec_false fact1781) (dec_false fact1782) (dec_false fact1783) (dec_false
    fact1784) (dec_false fact1785) (dec_true fact1786) (dec_false fact1787) (dec_false fact1788)

/-- Existence of the indicated topological profile. -/
theorem existsRow816 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135201795 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CorkscrewDispersionTreeUnit)), inferInstance, realises816⟩
-- 111000000010000011110000000100: corkscrew-dispersion-tree-non-urysohn

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness817 : (T0Space TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (T1Space
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (T2Space
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (¬(T25Space
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(RegularSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(NormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (PreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(DiscreteTopology
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM) ∧ (¬(CompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) ∧ (¬(ParacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM)) := ⟨fact661, fact658, fact657, fact665, fact667,
    fact669, fact671, fact679, fact681, fact683, fact685, fact688, fact687, fact692, fact694,
    fact697, fact675, fact674, fact673, fact1789, fact704, fact706, fact708, fact710, fact696,
    fact714, fact716, fact1790, fact677, fact720⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises817 : Core.studyRow (TopologyByExample.S1ClusterCT2NonUrysohnCM) = (fun i ↦
    (135201799 : Nat).testBit i.val) :=
  Core.mk_realises 135201799 (dec_true fact661) (dec_true fact658) (dec_true fact657) (dec_false
    fact665) (dec_false fact667) (dec_false fact669) (dec_false fact671) (dec_false fact679)
    (dec_false fact681) (dec_false fact683) (dec_true fact685) (dec_false fact688) (dec_false
    fact687) (dec_false fact692) (dec_false fact694) (dec_false fact697) (dec_true fact675)
    (dec_true fact674) (dec_true fact673) (dec_true fact1789) (dec_false fact704) (dec_false
    fact706) (dec_false fact708) (dec_false fact710) (dec_false fact696) (dec_false fact714)
    (dec_false fact716) (dec_true fact1790) (dec_false fact677) (dec_false fact720)

/-- Existence of the indicated topological profile. -/
theorem existsRow817 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135201799 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.S1ClusterCT2NonUrysohnCM), inferInstance, realises817⟩
-- 111101000010000011110000000100: corkscrew-dispersion-tree

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness819 : (T0Space TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (T1Space
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (T2Space
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (T25Space
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CorkscrewDispersionTreeUnit))
    ∧ (RegularSpace TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(NormalSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (PreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.CorkscrewDispersionTreeUnit)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(DiscreteTopology TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.CorkscrewDispersionTreeUnit))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.CorkscrewDispersionTreeUnit) ∧
    (¬(CompactSpace TopologyByExample.CorkscrewDispersionTreeUnit)) ∧ (¬(ParacompactSpace
    TopologyByExample.CorkscrewDispersionTreeUnit)) := ⟨fact1609, fact1608, fact1656, fact1655,
    fact1604, fact1606, fact1610, fact1613, fact1615, fact1617, fact1619, fact1623, fact1708,
    fact1626, fact1628, fact1712, fact1707, fact1621, fact1602, fact1622, fact1635, fact1637,
    fact1639, fact1641, fact1643, fact1646, fact1648, fact1650, fact1653, fact1657⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises819 : Core.studyRow (TopologyByExample.CorkscrewDispersionTreeUnit) = (fun i ↦
    (135201839 : Nat).testBit i.val) :=
  Core.mk_realises 135201839 (dec_true fact1609) (dec_true fact1608) (dec_true fact1656) (dec_true
    fact1655) (dec_false fact1604) (dec_true fact1606) (dec_false fact1610) (dec_false fact1613)
    (dec_false fact1615) (dec_false fact1617) (dec_true fact1619) (dec_false fact1623) (dec_false
    fact1708) (dec_false fact1626) (dec_false fact1628) (dec_false fact1712) (dec_true fact1707)
    (dec_true fact1621) (dec_true fact1602) (dec_true fact1622) (dec_false fact1635) (dec_false
    fact1637) (dec_false fact1639) (dec_false fact1641) (dec_false fact1643) (dec_false fact1646)
    (dec_false fact1648) (dec_true fact1650) (dec_false fact1653) (dec_false fact1657)

/-- Existence of the indicated topological profile. -/
theorem existsRow819 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135201839 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CorkscrewDispersionTreeUnit), inferInstance, realises819⟩
-- 111111100000000000011100000100: sum(complete-erdos-space, mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness832 : (T0Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))
    ∧ (¬(NormalSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos)
    ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos)
    ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (TotallySeparatedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos)
    ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)))) := ⟨fact1791, fact1792, fact1793, fact1794, fact1795,
    fact1796, fact1797, fact1798, fact1799, fact1800, fact1802, fact1803, fact1804, fact1805,
    fact1806, fact1807, fact1808, fact1809, fact1810, fact1811, fact1812, fact1813, fact1814,
    fact1815, fact1816, fact1817, fact1818, fact1819, fact1820, fact1821⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises832 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.MADPsiSpace)) = (fun i ↦ (137887871 : Nat).testBit i.val) :=
  Core.mk_realises 137887871 (dec_true fact1791) (dec_true fact1792) (dec_true fact1793) (dec_true
    fact1794) (dec_true fact1795) (dec_true fact1796) (dec_true fact1797) (dec_false fact1798)
    (dec_false fact1799) (dec_false fact1800) (dec_false fact1802) (dec_false fact1803) (dec_false
    fact1804) (dec_false fact1805) (dec_false fact1806) (dec_false fact1807) (dec_false fact1808)
    (dec_false fact1809) (dec_false fact1810) (dec_true fact1811) (dec_true fact1812) (dec_true
    fact1813) (dec_false fact1814) (dec_false fact1815) (dec_false fact1816) (dec_false fact1817)
    (dec_false fact1818) (dec_true fact1819) (dec_false fact1820) (dec_false fact1821)

/-- Existence of the indicated topological profile. -/
theorem existsRow832 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137887871 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.MADPsiSpace)), inferInstance,
    realises832⟩
-- 111111110000000000011100000100: sum(complete-erdos-space, product(cantor-set, omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness833 : (T0Space ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) ∧
    (RegularSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕
    ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos)
    ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.CompleteErdos)
    ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool)
    × (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ →
    Bool) × (TopologyByExample.OmegaOne)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) ∧
    (TotallySeparatedSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos) ⊕
    ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ →
    Bool) × (TopologyByExample.OmegaOne))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) ∧
    (¬(CompactSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))))) ∧ (¬(ParacompactSpace ((TopologyByExample.CompleteErdos) ⊕ ((ℕ
    → Bool) × (TopologyByExample.OmegaOne))))) := ⟨fact1822, fact1823, fact1824, fact1825,
    fact1826, fact1827, fact1828, fact1829, fact1830, fact1831, fact1835, fact1836, fact1837,
    fact1838, fact1839, fact1840, fact1841, fact1842, fact1843, fact1844, fact1845, fact1846,
    fact1847, fact1848, fact1849, fact1850, fact1851, fact1852, fact1853, fact1854⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises833 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) = (fun i ↦ (137887999 : Nat).testBit i.val) :=
  Core.mk_realises 137887999 (dec_true fact1822) (dec_true fact1823) (dec_true fact1824) (dec_true
    fact1825) (dec_true fact1826) (dec_true fact1827) (dec_true fact1828) (dec_true fact1829)
    (dec_false fact1830) (dec_false fact1831) (dec_false fact1835) (dec_false fact1836) (dec_false
    fact1837) (dec_false fact1838) (dec_false fact1839) (dec_false fact1840) (dec_false fact1841)
    (dec_false fact1842) (dec_false fact1843) (dec_true fact1844) (dec_true fact1845) (dec_true
    fact1846) (dec_false fact1847) (dec_false fact1848) (dec_false fact1849) (dec_false fact1850)
    (dec_false fact1851) (dec_true fact1852) (dec_false fact1853) (dec_false fact1854)

/-- Existence of the indicated topological profile. -/
theorem existsRow833 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137887999 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ ((ℕ → Bool) × (TopologyByExample.OmegaOne))),
    inferInstance, realises833⟩
-- 111111111000000000011100000100: sum(complete-erdos-space, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness834 : (T0Space ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))
    ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne))) ∧ (T2Space
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne))) ∧ (T25Space
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (RegularSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (TotallySeparatedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)))) := ⟨fact1855, fact1856, fact1857, fact1858, fact1859, fact1860,
    fact1861, fact1862, fact1863, fact1864, fact1865, fact1866, fact1867, fact1868, fact1869,
    fact1870, fact1871, fact1872, fact1873, fact1874, fact1875, fact1876, fact1877, fact1878,
    fact1879, fact1880, fact1881, fact1882, fact1883, fact1884⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises834 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.OmegaOne)) = (fun i ↦ (137888255 : Nat).testBit i.val) :=
  Core.mk_realises 137888255 (dec_true fact1855) (dec_true fact1856) (dec_true fact1857) (dec_true
    fact1858) (dec_true fact1859) (dec_true fact1860) (dec_true fact1861) (dec_true fact1862)
    (dec_true fact1863) (dec_false fact1864) (dec_false fact1865) (dec_false fact1866) (dec_false
    fact1867) (dec_false fact1868) (dec_false fact1869) (dec_false fact1870) (dec_false fact1871)
    (dec_false fact1872) (dec_false fact1873) (dec_true fact1874) (dec_true fact1875) (dec_true
    fact1876) (dec_false fact1877) (dec_false fact1878) (dec_false fact1879) (dec_false fact1880)
    (dec_false fact1881) (dec_true fact1882) (dec_false fact1883) (dec_false fact1884)

/-- Existence of the indicated topological profile. -/
theorem existsRow834 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137888255 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.OmegaOne)), inferInstance, realises834⟩
-- 000001110000010000000000000101: indiscrete-loop-blowup( sum( bernstein-connected-set,
--   continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness936 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) :=
    ⟨fact1886, fact1887, fact1888, fact1889, fact1890, fact1892, fact1894, fact1896, fact1898,
    fact1900, fact1903, fact1905, fact1907, fact1909, fact1911, fact1912, fact1913, fact1914,
    fact1915, fact1916, fact1917, fact1918, fact1919, fact1920, fact1923, fact1924, fact1925,
    fact1927, fact1929, fact1931⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises936 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))) = (fun i ↦
    (671097056 : Nat).testBit i.val) :=
  Core.mk_realises 671097056 (dec_false fact1886) (dec_false fact1887) (dec_false fact1888)
    (dec_false fact1889) (dec_false fact1890) (dec_true fact1892) (dec_true fact1894) (dec_true
    fact1896) (dec_false fact1898) (dec_false fact1900) (dec_false fact1903) (dec_false fact1905)
    (dec_false fact1907) (dec_true fact1909) (dec_false fact1911) (dec_false fact1912) (dec_false
    fact1913) (dec_false fact1914) (dec_false fact1915) (dec_false fact1916) (dec_false fact1917)
    (dec_false fact1918) (dec_false fact1919) (dec_false fact1920) (dec_false fact1923) (dec_false
    fact1924) (dec_false fact1925) (dec_true fact1927) (dec_false fact1929) (dec_true fact1931)

/-- Existence of the indicated topological profile. -/
theorem existsRow936 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097056 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))), inferInstance, realises936⟩
-- 111111110000010000000000000101: sum(bernstein-connected-set, continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness937 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T1Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T2Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T25Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (RegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (ParacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube))) := ⟨fact1932, fact1933, fact1934, fact1935, fact1936,
    fact1891, fact1893, fact1895, fact1897, fact1899, fact1902, fact1904, fact1906, fact1908,
    fact1910, fact1937, fact1938, fact1940, fact1941, fact1939, fact1942, fact1943, fact1944,
    fact1945, fact1946, fact1947, fact1948, fact1926, fact1928, fact1930⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises937 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (671097087 : Nat).testBit i.val) :=
  Core.mk_realises 671097087 (dec_true fact1932) (dec_true fact1933) (dec_true fact1934) (dec_true
    fact1935) (dec_true fact1936) (dec_true fact1891) (dec_true fact1893) (dec_true fact1895)
    (dec_false fact1897) (dec_false fact1899) (dec_false fact1902) (dec_false fact1904) (dec_false
    fact1906) (dec_true fact1908) (dec_false fact1910) (dec_false fact1937) (dec_false fact1938)
    (dec_false fact1940) (dec_false fact1941) (dec_false fact1939) (dec_false fact1942) (dec_false
    fact1943) (dec_false fact1944) (dec_false fact1945) (dec_false fact1946) (dec_false fact1947)
    (dec_false fact1948) (dec_true fact1926) (dec_false fact1928) (dec_true fact1930)

/-- Existence of the indicated topological profile. -/
theorem existsRow937 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097087 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.ContinuumCube)), inferInstance,
    realises937⟩
-- 000001111100011000000000000101: indiscrete-loop-blowup(discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness989 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ))))
    ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (ℕ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ))) := ⟨fact1950, fact1951, fact1954, fact1955,
    fact1956, fact1957, fact1958, fact1959, fact1960, fact1962, fact1963, fact1964, fact1965,
    fact1966, fact1952, fact1953, fact1967, fact1968, fact1969, fact1970, fact1971, fact1972,
    fact1973, fact1974, fact1975, fact1976, fact1977, fact1978, fact1979, fact1980⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises989 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (ℕ)) = (fun i ↦
    (671114208 : Nat).testBit i.val) :=
  Core.mk_realises 671114208 (dec_false fact1950) (dec_false fact1951) (dec_false fact1954)
    (dec_false fact1955) (dec_false fact1956) (dec_true fact1957) (dec_true fact1958) (dec_true
    fact1959) (dec_true fact1960) (dec_true fact1962) (dec_false fact1963) (dec_false fact1964)
    (dec_false fact1965) (dec_true fact1966) (dec_true fact1952) (dec_false fact1953) (dec_false
    fact1967) (dec_false fact1968) (dec_false fact1969) (dec_false fact1970) (dec_false fact1971)
    (dec_false fact1972) (dec_false fact1973) (dec_false fact1974) (dec_false fact1975) (dec_false
    fact1976) (dec_false fact1977) (dec_true fact1978) (dec_false fact1979) (dec_true fact1980)

/-- Existence of the indicated topological profile. -/
theorem existsRow989 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671114208 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (ℕ)), inferInstance, realises989⟩
-- 000001110011011000000000000101: wedge(real-line, indiscrete-tail-blowup(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness995 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) := ⟨fact1983,
    fact1985, fact1989, fact1991, fact1993, fact1995, fact1997, fact1999, fact2001, fact2003,
    fact2005, fact2006, fact2007, fact2009, fact2011, fact2013, fact2014, fact2017, fact2016,
    fact2019, fact2021, fact2023, fact2025, fact2027, fact2029, fact2031, fact2033, fact2035,
    fact2036, fact2038⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises995 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))) = (fun i ↦
    (671116512 : Nat).testBit i.val) :=
  Core.mk_realises 671116512 (dec_false fact1983) (dec_false fact1985) (dec_false fact1989)
    (dec_false fact1991) (dec_false fact1993) (dec_true fact1995) (dec_true fact1997) (dec_true
    fact1999) (dec_false fact2001) (dec_false fact2003) (dec_true fact2005) (dec_true fact2006)
    (dec_false fact2007) (dec_true fact2009) (dec_true fact2011) (dec_false fact2013) (dec_false
    fact2014) (dec_false fact2017) (dec_false fact2016) (dec_false fact2019) (dec_false fact2021)
    (dec_false fact2023) (dec_false fact2025) (dec_false fact2027) (dec_false fact2029) (dec_false
    fact2031) (dec_false fact2033) (dec_true fact2035) (dec_false fact2036) (dec_true fact2038)

/-- Existence of the indicated topological profile. -/
theorem existsRow995 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116512 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))), inferInstance, realises995⟩
-- 000000010011111000000000000101: indiscrete-loop-blowup( uniform-cone( product( discrete-naturals,
--   poset-two-zeros)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1003 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    ((ℕ) × (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))) := ⟨fact2040, fact2041, fact2046, fact2047, fact2048,
    fact2052, fact2055, fact2059, fact2062, fact2065, fact2068, fact2069, fact2071, fact2074,
    fact2044, fact2045, fact2075, fact2076, fact2077, fact2078, fact2079, fact2080, fact2081,
    fact2082, fact2086, fact2087, fact2088, fact2091, fact2093, fact2096⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1003 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))) = (fun i ↦
    (671120512 : Nat).testBit i.val) :=
  Core.mk_realises 671120512 (dec_false fact2040) (dec_false fact2041) (dec_false fact2046)
    (dec_false fact2047) (dec_false fact2048) (dec_false fact2052) (dec_false fact2055) (dec_true
    fact2059) (dec_false fact2062) (dec_false fact2065) (dec_true fact2068) (dec_true fact2069)
    (dec_true fact2071) (dec_true fact2074) (dec_true fact2044) (dec_false fact2045) (dec_false
    fact2075) (dec_false fact2076) (dec_false fact2077) (dec_false fact2078) (dec_false fact2079)
    (dec_false fact2080) (dec_false fact2081) (dec_false fact2082) (dec_false fact2086) (dec_false
    fact2087) (dec_false fact2088) (dec_true fact2091) (dec_false fact2093) (dec_true fact2096)

/-- Existence of the indicated topological profile. -/
theorem existsRow1003 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120512 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))), inferInstance, realises1003⟩
-- 000001110011111000000000000101: wedge(real-line, indiscrete-loop-blowup(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1005 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) := ⟨fact2098,
    fact2100, fact2102, fact2104, fact2106, fact2108, fact2110, fact2112, fact2113, fact2115,
    fact2117, fact2119, fact2120, fact2121, fact2122, fact2123, fact2124, fact2127, fact2126,
    fact2128, fact2130, fact2132, fact2134, fact2135, fact2137, fact2139, fact2141, fact2143,
    fact2144, fact2146⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1005 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) = (fun i ↦
    (671120608 : Nat).testBit i.val) :=
  Core.mk_realises 671120608 (dec_false fact2098) (dec_false fact2100) (dec_false fact2102)
    (dec_false fact2104) (dec_false fact2106) (dec_true fact2108) (dec_true fact2110) (dec_true
    fact2112) (dec_false fact2113) (dec_false fact2115) (dec_true fact2117) (dec_true fact2119)
    (dec_true fact2120) (dec_true fact2121) (dec_true fact2122) (dec_false fact2123) (dec_false
    fact2124) (dec_false fact2127) (dec_false fact2126) (dec_false fact2128) (dec_false fact2130)
    (dec_false fact2132) (dec_false fact2134) (dec_false fact2135) (dec_false fact2137) (dec_false
    fact2139) (dec_false fact2141) (dec_true fact2143) (dec_false fact2144) (dec_true fact2146)

/-- Existence of the indicated topological profile. -/
theorem existsRow1005 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120608 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))), inferInstance, realises1005⟩
-- 100000010000011100000000000101: wedge(discrete-naturals, open-extension(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1014 : (T0Space (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℕ) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℕ) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) := ⟨fact2147,
    fact2148, fact2149, fact2150, fact2151, fact2152, fact2153, fact2154, fact2155, fact2156,
    fact2157, fact2158, fact2159, fact2160, fact2161, fact2162, fact2163, fact2164, fact2165,
    fact2166, fact2167, fact2168, fact2169, fact2170, fact2171, fact2172, fact2173, fact2174,
    fact2175, fact2176⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1014 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) = (fun i ↦ (671146113 :
    Nat).testBit i.val) :=
  Core.mk_realises 671146113 (dec_true fact2147) (dec_false fact2148) (dec_false fact2149)
    (dec_false fact2150) (dec_false fact2151) (dec_false fact2152) (dec_false fact2153) (dec_true
    fact2154) (dec_false fact2155) (dec_false fact2156) (dec_false fact2157) (dec_false fact2158)
    (dec_false fact2159) (dec_true fact2160) (dec_true fact2161) (dec_true fact2162) (dec_false
    fact2163) (dec_false fact2164) (dec_false fact2165) (dec_false fact2166) (dec_false fact2167)
    (dec_false fact2168) (dec_false fact2169) (dec_false fact2170) (dec_false fact2171) (dec_false
    fact2172) (dec_false fact2173) (dec_true fact2174) (dec_false fact2175) (dec_true fact2176)

/-- Existence of the indicated topological profile. -/
theorem existsRow1014 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146113 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))), inferInstance, realises1014⟩
-- 000001110000011100000000000101: sum(continuum-cube, double-pointed-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1015 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))))
    ∧ (¬(T1Space ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool
    ⊤))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ ×
    WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ
    × WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤))) := ⟨fact2177, fact2178,
    fact2179, fact2180, fact2181, fact2182, fact2183, fact2184, fact2185, fact2186, fact2189,
    fact2190, fact2191, fact2192, fact2193, fact2194, fact2195, fact2197, fact2198, fact2199,
    fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2206, fact2207, fact2208,
    fact2209⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1015 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool
    ⊤)) = (fun i ↦ (671146208 : Nat).testBit i.val) :=
  Core.mk_realises 671146208 (dec_false fact2177) (dec_false fact2178) (dec_false fact2179)
    (dec_false fact2180) (dec_false fact2181) (dec_true fact2182) (dec_true fact2183) (dec_true
    fact2184) (dec_false fact2185) (dec_false fact2186) (dec_false fact2189) (dec_false fact2190)
    (dec_false fact2191) (dec_true fact2192) (dec_true fact2193) (dec_true fact2194) (dec_false
    fact2195) (dec_false fact2197) (dec_false fact2198) (dec_false fact2199) (dec_false fact2200)
    (dec_false fact2201) (dec_false fact2202) (dec_false fact2203) (dec_false fact2204) (dec_false
    fact2205) (dec_false fact2206) (dec_true fact2207) (dec_false fact2208) (dec_true fact2209)

/-- Existence of the indicated topological profile. -/
theorem existsRow1015 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146208 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (ℝ × WithTopology Bool ⊤)), inferInstance, realises1015⟩
-- 111111110000011100000000000101: sum(continuum-cube, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1016 : (T0Space ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (T1Space
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (T2Space ((TopologyByExample.ContinuumCube) ⊕
    (ℝ))) ∧ (T25Space ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧
    (RegularSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) ∧ (¬(CompactSpace ((TopologyByExample.ContinuumCube)
    ⊕ (ℝ)))) ∧ (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕ (ℝ))) := ⟨fact2210, fact2211,
    fact2212, fact2213, fact2214, fact2215, fact2216, fact2217, fact2218, fact2219, fact2220,
    fact2221, fact2222, fact2223, fact2224, fact2225, fact2226, fact2228, fact2229, fact2227,
    fact2230, fact2231, fact2232, fact2233, fact2234, fact2235, fact2236, fact2237, fact2238,
    fact2239⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1016 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (ℝ)) = (fun i ↦
    (671146239 : Nat).testBit i.val) :=
  Core.mk_realises 671146239 (dec_true fact2210) (dec_true fact2211) (dec_true fact2212) (dec_true
    fact2213) (dec_true fact2214) (dec_true fact2215) (dec_true fact2216) (dec_true fact2217)
    (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false fact2221) (dec_false
    fact2222) (dec_true fact2223) (dec_true fact2224) (dec_true fact2225) (dec_false fact2226)
    (dec_false fact2228) (dec_false fact2229) (dec_false fact2227) (dec_false fact2230) (dec_false
    fact2231) (dec_false fact2232) (dec_false fact2233) (dec_false fact2234) (dec_false fact2235)
    (dec_false fact2236) (dec_true fact2237) (dec_false fact2238) (dec_true fact2239)

/-- Existence of the indicated topological profile. -/
theorem existsRow1016 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146239 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (ℝ)), inferInstance, realises1016⟩
-- 000000011000011100000000000101: wedge(discrete-naturals, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1017 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) := ⟨fact2240, fact2241, fact2242,
    fact2243, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251,
    fact2252, fact2253, fact2254, fact2255, fact2256, fact2257, fact2258, fact2259, fact2260,
    fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1017 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℕ)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))) = (fun i ↦ (671146368 :
    Nat).testBit i.val) :=
  Core.mk_realises 671146368 (dec_false fact2240) (dec_false fact2241) (dec_false fact2242)
    (dec_false fact2243) (dec_false fact2244) (dec_false fact2245) (dec_false fact2246) (dec_true
    fact2247) (dec_true fact2248) (dec_false fact2249) (dec_false fact2250) (dec_false fact2251)
    (dec_false fact2252) (dec_true fact2253) (dec_true fact2254) (dec_true fact2255) (dec_false
    fact2256) (dec_false fact2257) (dec_false fact2258) (dec_false fact2259) (dec_false fact2260)
    (dec_false fact2261) (dec_false fact2262) (dec_false fact2263) (dec_false fact2264) (dec_false
    fact2265) (dec_false fact2266) (dec_true fact2267) (dec_false fact2268) (dec_true fact2269)

/-- Existence of the indicated topological profile. -/
theorem existsRow1017 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146368 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℕ) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))), inferInstance, realises1017⟩
-- 100000010011111100000000000101: wedge(real-line, open-extension(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1030 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) := ⟨fact2270,
    fact2271, fact2272, fact2273, fact2274, fact2275, fact2276, fact2277, fact2278, fact2279,
    fact2281, fact2283, fact2284, fact2285, fact2286, fact2287, fact2289, fact2290, fact2288,
    fact2291, fact2292, fact2293, fact2294, fact2295, fact2296, fact2297, fact2298, fact2299,
    fact2300, fact2301⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1030 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))) = (fun i ↦ (671153281 :
    Nat).testBit i.val) :=
  Core.mk_realises 671153281 (dec_true fact2270) (dec_false fact2271) (dec_false fact2272)
    (dec_false fact2273) (dec_false fact2274) (dec_false fact2275) (dec_false fact2276) (dec_true
    fact2277) (dec_false fact2278) (dec_false fact2279) (dec_true fact2281) (dec_true fact2283)
    (dec_true fact2284) (dec_true fact2285) (dec_true fact2286) (dec_true fact2287) (dec_false
    fact2289) (dec_false fact2290) (dec_false fact2288) (dec_false fact2291) (dec_false fact2292)
    (dec_false fact2293) (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false
    fact2297) (dec_false fact2298) (dec_true fact2299) (dec_false fact2300) (dec_true fact2301)

/-- Existence of the indicated topological profile. -/
theorem existsRow1030 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153281 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))), inferInstance, realises1030⟩
-- 000001110011111100000000000101: product(continuum-cube, double-pointed-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1031 : (¬(T0Space ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))))
    ∧ (¬(T1Space ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool
    ⊤))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology
    Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) × (ℝ
    × WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤))) := ⟨fact2302, fact2303,
    fact2304, fact2305, fact2306, fact2307, fact2308, fact2312, fact2313, fact2314, fact2315,
    fact2316, fact2317, fact2318, fact2319, fact2320, fact2323, fact2324, fact2325, fact2326,
    fact2327, fact2328, fact2329, fact2330, fact2331, fact2332, fact2333, fact2334, fact2335,
    fact2336⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1031 : Core.studyRow ((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool
    ⊤)) = (fun i ↦ (671153376 : Nat).testBit i.val) :=
  Core.mk_realises 671153376 (dec_false fact2302) (dec_false fact2303) (dec_false fact2304)
    (dec_false fact2305) (dec_false fact2306) (dec_true fact2307) (dec_true fact2308) (dec_true
    fact2312) (dec_false fact2313) (dec_false fact2314) (dec_true fact2315) (dec_true fact2316)
    (dec_true fact2317) (dec_true fact2318) (dec_true fact2319) (dec_true fact2320) (dec_false
    fact2323) (dec_false fact2324) (dec_false fact2325) (dec_false fact2326) (dec_false fact2327)
    (dec_false fact2328) (dec_false fact2329) (dec_false fact2330) (dec_false fact2331) (dec_false
    fact2332) (dec_false fact2333) (dec_true fact2334) (dec_false fact2335) (dec_true fact2336)

/-- Existence of the indicated topological profile. -/
theorem existsRow1031 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153376 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) × (ℝ × WithTopology Bool ⊤)), inferInstance, realises1031⟩
-- 111111110011111100000000000101: wedge(continuum-cube, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1032 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (ℝ))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (ℝ))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (ℝ))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ))) := ⟨fact2337,
    fact2338, fact2339, fact2340, fact2341, fact2342, fact2343, fact2344, fact2345, fact2346,
    fact2347, fact2348, fact2349, fact2350, fact2351, fact2352, fact2354, fact2355, fact2356,
    fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363, fact2364, fact2365,
    fact2366, fact2367⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1032 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (ℝ)) = (fun i ↦ (671153407 : Nat).testBit i.val) :=
  Core.mk_realises 671153407 (dec_true fact2337) (dec_true fact2338) (dec_true fact2339) (dec_true
    fact2340) (dec_true fact2341) (dec_true fact2342) (dec_true fact2343) (dec_true fact2344)
    (dec_false fact2345) (dec_false fact2346) (dec_true fact2347) (dec_true fact2348) (dec_true
    fact2349) (dec_true fact2350) (dec_true fact2351) (dec_true fact2352) (dec_false fact2354)
    (dec_false fact2355) (dec_false fact2356) (dec_false fact2357) (dec_false fact2358) (dec_false
    fact2359) (dec_false fact2360) (dec_false fact2361) (dec_false fact2362) (dec_false fact2363)
    (dec_false fact2364) (dec_true fact2365) (dec_false fact2366) (dec_true fact2367)

/-- Existence of the indicated topological profile. -/
theorem existsRow1032 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153407 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube) (ℝ)), inferInstance,
    realises1032⟩
-- 111111110000000000011100000101: product(complete-erdos-space, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1105 : (T0Space ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T1Space ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T2Space ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T25Space ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ)))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.CompleteErdos) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ×
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(DiscreteTopology ((TopologyByExample.CompleteErdos) ×
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace
    ((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ)))) := ⟨fact2368,
    fact2369, fact2370, fact2371, fact2372, fact2373, fact2374, fact2376, fact2378, fact2379,
    fact2381, fact2382, fact2383, fact2384, fact2385, fact2386, fact2387, fact2388, fact2389,
    fact2390, fact2391, fact2392, fact2393, fact2394, fact2395, fact2396, fact2397, fact2398,
    fact2399, fact2375⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1105 : Core.studyRow ((TopologyByExample.CompleteErdos) × (OnePoint
    (WithDiscreteTopology ℝ))) = (fun i ↦ (674758911 : Nat).testBit i.val) :=
  Core.mk_realises 674758911 (dec_true fact2368) (dec_true fact2369) (dec_true fact2370) (dec_true
    fact2371) (dec_true fact2372) (dec_true fact2373) (dec_true fact2374) (dec_true fact2376)
    (dec_false fact2378) (dec_false fact2379) (dec_false fact2381) (dec_false fact2382) (dec_false
    fact2383) (dec_false fact2384) (dec_false fact2385) (dec_false fact2386) (dec_false fact2387)
    (dec_false fact2388) (dec_false fact2389) (dec_true fact2390) (dec_true fact2391) (dec_true
    fact2392) (dec_false fact2393) (dec_false fact2394) (dec_false fact2395) (dec_false fact2396)
    (dec_false fact2397) (dec_true fact2398) (dec_false fact2399) (dec_true fact2375)

/-- Existence of the indicated topological profile. -/
theorem existsRow1105 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (674758911 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) × (OnePoint (WithDiscreteTopology ℝ))), inferInstance,
    realises1105⟩
-- 111111111000000000011100000101: sum(complete-erdos-space, fort-uncountable)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1106 : (T0Space ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))
    ∧ (CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology
    ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ)))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (OnePoint (WithDiscreteTopology ℝ)))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology
    ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (¬(DiscreteTopology ((TopologyByExample.CompleteErdos) ⊕
    (OnePoint (WithDiscreteTopology ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))))) ∧ (ParacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ)))) := ⟨fact2400,
    fact2401, fact2402, fact2403, fact2404, fact2405, fact2406, fact2407, fact2408, fact2409,
    fact2410, fact2411, fact2412, fact2413, fact2414, fact2415, fact2416, fact2417, fact2418,
    fact2419, fact2420, fact2421, fact2422, fact2423, fact2424, fact2425, fact2426, fact2427,
    fact2428, fact2429⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1106 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕ (OnePoint
    (WithDiscreteTopology ℝ))) = (fun i ↦ (674759167 : Nat).testBit i.val) :=
  Core.mk_realises 674759167 (dec_true fact2400) (dec_true fact2401) (dec_true fact2402) (dec_true
    fact2403) (dec_true fact2404) (dec_true fact2405) (dec_true fact2406) (dec_true fact2407)
    (dec_true fact2408) (dec_false fact2409) (dec_false fact2410) (dec_false fact2411) (dec_false
    fact2412) (dec_false fact2413) (dec_false fact2414) (dec_false fact2415) (dec_false fact2416)
    (dec_false fact2417) (dec_false fact2418) (dec_true fact2419) (dec_true fact2420) (dec_true
    fact2421) (dec_false fact2422) (dec_false fact2423) (dec_false fact2424) (dec_false fact2425)
    (dec_false fact2426) (dec_true fact2427) (dec_false fact2428) (dec_true fact2429)

/-- Existence of the indicated topological profile. -/
theorem existsRow1106 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (674759167 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (OnePoint (WithDiscreteTopology ℝ))), inferInstance,
    realises1106⟩
-- 111111111100000000011100000101: sum(appert-space, complete-erdos-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1107 : (T0Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧
    (T1Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (T2Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (T25Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (RegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (CompletelyRegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (NormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (CompletelyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert)
    ⊕ (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)))) ∧ (ParacompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos))) := ⟨fact2430, fact2431,
    fact2432, fact2433, fact2434, fact2435, fact2436, fact2437, fact2438, fact2439, fact2442,
    fact2443, fact2444, fact2445, fact2446, fact2447, fact2448, fact2449, fact2450, fact2451,
    fact2440, fact2452, fact2453, fact2454, fact2441, fact2455, fact2456, fact2457, fact2458,
    fact2459⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1107 : Core.studyRow ((TopologyByExample.Appert) ⊕
    (TopologyByExample.CompleteErdos)) = (fun i ↦ (674759679 : Nat).testBit i.val) :=
  Core.mk_realises 674759679 (dec_true fact2430) (dec_true fact2431) (dec_true fact2432) (dec_true
    fact2433) (dec_true fact2434) (dec_true fact2435) (dec_true fact2436) (dec_true fact2437)
    (dec_true fact2438) (dec_true fact2439) (dec_false fact2442) (dec_false fact2443) (dec_false
    fact2444) (dec_false fact2445) (dec_false fact2446) (dec_false fact2447) (dec_false fact2448)
    (dec_false fact2449) (dec_false fact2450) (dec_true fact2451) (dec_true fact2440) (dec_true
    fact2452) (dec_false fact2453) (dec_false fact2454) (dec_false fact2441) (dec_false fact2455)
    (dec_false fact2456) (dec_true fact2457) (dec_false fact2458) (dec_true fact2459)

/-- Existence of the indicated topological profile. -/
theorem existsRow1107 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (674759679 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (TopologyByExample.CompleteErdos)), inferInstance, realises1107⟩
-- 000001111100011100000010000101: sum(discrete-naturals, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1112 : (¬(T0Space ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T1Space ((ℕ) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(T2Space ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space ((ℕ) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (RegularSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (CompletelyRegularSpace ((ℕ) ⊕ (WithTopology (ℝ)
    ⊤))) ∧ (NormalSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace ((ℕ) ⊕ (WithTopology
    (ℝ) ⊤))) ∧ (PerfectlyNormalSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (¬(PreconnectedSpace ((ℕ) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (LocallyConnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (LocallyPathConnectedSpace ((ℕ) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℕ) ⊕ (WithTopology (ℝ)
    ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (ZeroDimensionalSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace
    ((ℕ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (ParacompactSpace ((ℕ) ⊕ (WithTopology (ℝ) ⊤))) := ⟨fact2460,
    fact2461, fact2462, fact2463, fact2464, fact2465, fact2466, fact2467, fact2468, fact2469,
    fact2471, fact2472, fact2473, fact2474, fact2475, fact2476, fact2477, fact2478, fact2479,
    fact2480, fact2481, fact2482, fact2483, fact2484, fact2485, fact2486, fact2487, fact2488,
    fact2489, fact2490⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1112 : Core.studyRow ((ℕ) ⊕ (WithTopology (ℝ) ⊤)) = (fun i ↦ (675341280 :
    Nat).testBit i.val) :=
  Core.mk_realises 675341280 (dec_false fact2460) (dec_false fact2461) (dec_false fact2462)
    (dec_false fact2463) (dec_false fact2464) (dec_true fact2465) (dec_true fact2466) (dec_true
    fact2467) (dec_true fact2468) (dec_true fact2469) (dec_false fact2471) (dec_false fact2472)
    (dec_false fact2473) (dec_true fact2474) (dec_true fact2475) (dec_true fact2476) (dec_false
    fact2477) (dec_false fact2478) (dec_false fact2479) (dec_false fact2480) (dec_false fact2481)
    (dec_false fact2482) (dec_true fact2483) (dec_false fact2484) (dec_false fact2485) (dec_false
    fact2486) (dec_false fact2487) (dec_true fact2488) (dec_false fact2489) (dec_true fact2490)

/-- Existence of the indicated topological profile. -/
theorem existsRow1112 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (675341280 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (WithTopology (ℝ) ⊤)), inferInstance, realises1112⟩
-- 100000010000011000000001000101: sum(discrete-naturals, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1123 : (T0Space ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(T25Space ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))
    ∧ (¬(CompletelyNormalSpace ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PerfectlyNormalSpace ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace ((ℕ)
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyPathConnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ScatteredSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace ((ℕ) ⊕
    (TopologyByExample.PosetTwoZeros))) := ⟨fact2491, fact2492, fact2493, fact2494, fact2495,
    fact2496, fact2497, fact2498, fact2499, fact2500, fact2501, fact2502, fact2503, fact2504,
    fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2511, fact2512, fact2513,
    fact2514, fact2515, fact2516, fact2517, fact2518, fact2519, fact2520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1123 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)) = (fun i ↦
    (679501953 : Nat).testBit i.val) :=
  Core.mk_realises 679501953 (dec_true fact2491) (dec_false fact2492) (dec_false fact2493)
    (dec_false fact2494) (dec_false fact2495) (dec_false fact2496) (dec_false fact2497) (dec_true
    fact2498) (dec_false fact2499) (dec_false fact2500) (dec_false fact2501) (dec_false fact2502)
    (dec_false fact2503) (dec_true fact2504) (dec_true fact2505) (dec_false fact2506) (dec_false
    fact2507) (dec_false fact2508) (dec_false fact2509) (dec_false fact2510) (dec_false fact2511)
    (dec_false fact2512) (dec_false fact2513) (dec_true fact2514) (dec_false fact2515) (dec_false
    fact2516) (dec_false fact2517) (dec_true fact2518) (dec_false fact2519) (dec_true fact2520)

/-- Existence of the indicated topological profile. -/
theorem existsRow1123 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679501953 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance, realises1123⟩
-- 100000011000011000000001000101: sum(discrete-naturals, open-extension(discrete-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1124 : (T0Space ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ)))) ∧ (¬(T1Space ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(T2Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (ℕ))))) ∧ (¬(T25Space ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ)))))
    ∧ (¬(RegularSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(CompletelyRegularSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))))) ∧ (NormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) ∧ (CompletelyNormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) ∧ (¬(PerfectlyNormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(PreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) ∧ (LocallyPathConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TotallyDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(ZeroDimensionalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (TopologyByExample.ScatteredSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (ℕ))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (ℕ)))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ))))) ∧ (ParacompactSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (ℕ)))) := ⟨fact2522, fact2524, fact2526, fact2528, fact2530,
    fact2532, fact2534, fact2536, fact2538, fact2540, fact2544, fact2547, fact2548, fact2550,
    fact2552, fact2555, fact2556, fact2557, fact2543, fact2559, fact2561, fact2563, fact2565,
    fact2546, fact2567, fact2569, fact2571, fact2574, fact2575, fact2577⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1124 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))) = (fun i ↦
    (679502209 : Nat).testBit i.val) :=
  Core.mk_realises 679502209 (dec_true fact2522) (dec_false fact2524) (dec_false fact2526)
    (dec_false fact2528) (dec_false fact2530) (dec_false fact2532) (dec_false fact2534) (dec_true
    fact2536) (dec_true fact2538) (dec_false fact2540) (dec_false fact2544) (dec_false fact2547)
    (dec_false fact2548) (dec_true fact2550) (dec_true fact2552) (dec_false fact2555) (dec_false
    fact2556) (dec_false fact2557) (dec_false fact2543) (dec_false fact2559) (dec_false fact2561)
    (dec_false fact2563) (dec_false fact2565) (dec_true fact2546) (dec_false fact2567) (dec_false
    fact2569) (dec_false fact2571) (dec_true fact2574) (dec_false fact2575) (dec_true fact2577)

/-- Existence of the indicated topological profile. -/
theorem existsRow1124 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679502209 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.OpenExtension (ℕ))), inferInstance, realises1124⟩
-- 111111111100000000011100010101: sum(complete-erdos-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1148 : (T0Space ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕
    (ℚ))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧
    (RegularSpace ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (NormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (ℚ))) ∧ (CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.CompleteErdos)
    ⊕ (ℚ)))) ∧ (ParacompactSpace ((TopologyByExample.CompleteErdos) ⊕ (ℚ))) := ⟨fact2578, fact2579,
    fact2580, fact2581, fact2582, fact2583, fact2584, fact2585, fact2586, fact2587, fact2589,
    fact2590, fact2591, fact2592, fact2593, fact2594, fact2595, fact2596, fact2597, fact2598,
    fact2599, fact2600, fact2601, fact2602, fact2603, fact2604, fact2605, fact2606, fact2607,
    fact2608⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1148 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕ (ℚ)) = (fun i ↦
    (708314111 : Nat).testBit i.val) :=
  Core.mk_realises 708314111 (dec_true fact2578) (dec_true fact2579) (dec_true fact2580) (dec_true
    fact2581) (dec_true fact2582) (dec_true fact2583) (dec_true fact2584) (dec_true fact2585)
    (dec_true fact2586) (dec_true fact2587) (dec_false fact2589) (dec_false fact2590) (dec_false
    fact2591) (dec_false fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2595)
    (dec_false fact2596) (dec_false fact2597) (dec_true fact2598) (dec_true fact2599) (dec_true
    fact2600) (dec_false fact2601) (dec_false fact2602) (dec_false fact2603) (dec_true fact2604)
    (dec_false fact2605) (dec_true fact2606) (dec_false fact2607) (dec_true fact2608)

/-- Existence of the indicated topological profile. -/
theorem existsRow1148 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (708314111 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (ℚ)), inferInstance, realises1148⟩
-- 111111111100000000011111011101: sum( discrete-naturals, one-point-compactification(
--   discrete-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1161 : (T0Space ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (T1Space ((ℕ) ⊕ (OnePoint (ℕ)))) ∧
    (T2Space ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (T25Space ((ℕ) ⊕ (OnePoint (ℕ)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (RegularSpace ((ℕ) ⊕
    (OnePoint (ℕ)))) ∧ (CompletelyRegularSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (NormalSpace ((ℕ) ⊕
    (OnePoint (ℕ)))) ∧ (CompletelyNormalSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (PerfectlyNormalSpace ((ℕ)
    ⊕ (OnePoint (ℕ)))) ∧ (¬(PreconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧ (¬(LocallyConnectedSpace ((ℕ)
    ⊕ (OnePoint (ℕ))))) ∧ (¬(LocallyPathConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧
    (TotallyDisconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (TotallySeparatedSpace ((ℕ) ⊕ (OnePoint
    (ℕ)))) ∧ (ZeroDimensionalSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (TopologyByExample.ScatteredSpace ((ℕ)
    ⊕ (OnePoint (ℕ)))) ∧ (¬(DiscreteTopology ((ℕ) ⊕ (OnePoint (ℕ))))) ∧
    (TopologicalSpace.MetrizableSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (OnePoint (ℕ)))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (OnePoint (ℕ))))) ∧ (ParacompactSpace ((ℕ) ⊕ (OnePoint (ℕ)))) := ⟨fact2610, fact2612, fact2615,
    fact2617, fact2620, fact2622, fact2623, fact2625, fact2627, fact2630, fact2636, fact2639,
    fact2640, fact2642, fact2645, fact2646, fact2647, fact2652, fact2638, fact2654, fact2633,
    fact2657, fact2658, fact2637, fact2635, fact2662, fact2665, fact2668, fact2651, fact2650⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1161 : Core.studyRow ((ℕ) ⊕ (OnePoint (ℕ))) = (fun i ↦ (788005887 : Nat).testBit
    i.val) :=
  Core.mk_realises 788005887 (dec_true fact2610) (dec_true fact2612) (dec_true fact2615) (dec_true
    fact2617) (dec_true fact2620) (dec_true fact2622) (dec_true fact2623) (dec_true fact2625)
    (dec_true fact2627) (dec_true fact2630) (dec_false fact2636) (dec_false fact2639) (dec_false
    fact2640) (dec_false fact2642) (dec_false fact2645) (dec_false fact2646) (dec_false fact2647)
    (dec_false fact2652) (dec_false fact2638) (dec_true fact2654) (dec_true fact2633) (dec_true
    fact2657) (dec_true fact2658) (dec_true fact2637) (dec_false fact2635) (dec_true fact2662)
    (dec_true fact2665) (dec_true fact2668) (dec_false fact2651) (dec_true fact2650)

/-- Existence of the indicated topological profile. -/
theorem existsRow1161 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (788005887 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (OnePoint (ℕ))), inferInstance, realises1161⟩
-- 111111111100011100011111111101: discrete-naturals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1162 : (T0Space ℕ) ∧ (T1Space ℕ) ∧ (T2Space ℕ) ∧ (T25Space ℕ) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ℕ) ∧ (RegularSpace ℕ) ∧ (CompletelyRegularSpace
    ℕ) ∧ (NormalSpace ℕ) ∧ (CompletelyNormalSpace ℕ) ∧ (PerfectlyNormalSpace ℕ) ∧
    (¬(PreconnectedSpace ℕ)) ∧ (¬(TopologyByExample.PathPreconnectedSpace ℕ)) ∧
    (¬(TopologyByExample.ArcConnectedSpace ℕ)) ∧ (LocallyConnectedSpace ℕ) ∧
    (LocallyPathConnectedSpace ℕ) ∧ (TopologyByExample.LocallyArcConnectedSpace ℕ) ∧
    (¬(TopologyByExample.BiconnectedSpace ℕ)) ∧ (¬(TopologyByExample.HasDispersionPoint ℕ)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ℕ)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ℕ) ∧ (TotallyDisconnectedSpace ℕ) ∧
    (TotallySeparatedSpace ℕ) ∧ (ZeroDimensionalSpace ℕ) ∧ (TopologyByExample.ScatteredSpace ℕ) ∧
    (DiscreteTopology ℕ) ∧ (TopologicalSpace.MetrizableSpace ℕ) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ℕ) ∧ (TopologyByExample.CountablyMetacompactSpace
    ℕ) ∧ (¬(CompactSpace ℕ)) ∧ (ParacompactSpace ℕ) := ⟨Shared02.fact261, Shared02.fact274,
    Shared02.fact273, Shared02.fact279, Shared02.fact262, Shared03.fact703, Shared03.fact679,
    Shared02.fact268, Shared02.fact250, fact1961, Shared03.fact684, Shared03.fact701,
    Shared02.fact246, Shared02.fact265, Shared02.fact266, Shared02.fact264, fact2669, fact2670,
    Shared03.fact707, Shared02.fact277, Shared02.fact276, Shared02.fact275, Shared03.fact678,
    Shared02.fact243, Shared03.fact669, Shared03.fact698, Shared02.fact248, Shared03.fact688,
    Shared03.fact671, Shared03.fact699⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1162 : Core.studyRow (ℕ) = (fun i ↦ (804840447 : Nat).testBit i.val) :=
  Core.mk_realises 804840447 (dec_true Shared02.fact261) (dec_true Shared02.fact274) (dec_true
    Shared02.fact273) (dec_true Shared02.fact279) (dec_true Shared02.fact262) (dec_true
    Shared03.fact703) (dec_true Shared03.fact679) (dec_true Shared02.fact268) (dec_true
    Shared02.fact250) (dec_true fact1961) (dec_false Shared03.fact684) (dec_false Shared03.fact701)
    (dec_false Shared02.fact246) (dec_true Shared02.fact265) (dec_true Shared02.fact266) (dec_true
    Shared02.fact264) (dec_false fact2669) (dec_false fact2670) (dec_false Shared03.fact707)
    (dec_true Shared02.fact277) (dec_true Shared02.fact276) (dec_true Shared02.fact275) (dec_true
    Shared03.fact678) (dec_true Shared02.fact243) (dec_true Shared03.fact669) (dec_true
    Shared03.fact698) (dec_true Shared02.fact248) (dec_true Shared03.fact688) (dec_false
    Shared03.fact671) (dec_true Shared03.fact699)

/-- Existence of the indicated topological profile. -/
theorem existsRow1162 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (804840447 : Nat).testBit i.val) :=
  ⟨(ℕ), inferInstance, realises1162⟩
-- 000001110000010000000000000111: sum(continuum-cube, indiscrete-loop-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1217 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T1Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T25Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (NormalSpace ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompactSpace ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (ParacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) := ⟨fact2671, fact2672, fact2673, fact2674, fact2675,
    fact2676, fact2677, fact2678, fact2679, fact2680, fact2682, fact2683, fact2684, fact2685,
    fact2686, fact2687, fact2688, fact2689, fact2690, fact2691, fact2692, fact2693, fact2694,
    fact2695, fact2696, fact2697, fact2698, fact2699, fact2700, fact2701⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1217 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (939532512 : Nat).testBit i.val) :=
  Core.mk_realises 939532512 (dec_false fact2671) (dec_false fact2672) (dec_false fact2673)
    (dec_false fact2674) (dec_false fact2675) (dec_true fact2676) (dec_true fact2677) (dec_true
    fact2678) (dec_false fact2679) (dec_false fact2680) (dec_false fact2682) (dec_false fact2683)
    (dec_false fact2684) (dec_true fact2685) (dec_false fact2686) (dec_false fact2687) (dec_false
    fact2688) (dec_false fact2689) (dec_false fact2690) (dec_false fact2691) (dec_false fact2692)
    (dec_false fact2693) (dec_false fact2694) (dec_false fact2695) (dec_false fact2696) (dec_false
    fact2697) (dec_false fact2698) (dec_true fact2699) (dec_true fact2700) (dec_true fact2701)

/-- Existence of the indicated topological profile. -/
theorem existsRow1217 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532512 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises1217⟩
-- 111111110000010000000000000111: sum(continuum-cube, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1218 : (T0Space ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T1Space ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T2Space ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T25Space ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (RegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube)
    ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube)
    ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) := ⟨fact2702, fact2703, fact2704, fact2705, fact2706,
    fact2707, fact2708, fact2709, fact2710, fact2711, fact2713, fact2714, fact2715, fact2716,
    fact2717, fact2718, fact2719, fact2721, fact2722, fact2720, fact2723, fact2724, fact2725,
    fact2726, fact2727, fact2728, fact2729, fact2730, fact2731, fact2732⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1218 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (939532543 : Nat).testBit i.val) :=
  Core.mk_realises 939532543 (dec_true fact2702) (dec_true fact2703) (dec_true fact2704) (dec_true
    fact2705) (dec_true fact2706) (dec_true fact2707) (dec_true fact2708) (dec_true fact2709)
    (dec_false fact2710) (dec_false fact2711) (dec_false fact2713) (dec_false fact2714) (dec_false
    fact2715) (dec_true fact2716) (dec_false fact2717) (dec_false fact2718) (dec_false fact2719)
    (dec_false fact2721) (dec_false fact2722) (dec_false fact2720) (dec_false fact2723) (dec_false
    fact2724) (dec_false fact2725) (dec_false fact2726) (dec_false fact2727) (dec_false fact2728)
    (dec_false fact2729) (dec_true fact2730) (dec_true fact2731) (dec_true fact2732)

/-- Existence of the indicated topological profile. -/
theorem existsRow1218 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532543 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (OnePoint TopologyByExample.OpenLongRay)), inferInstance,
    realises1218⟩
-- 000001110011010000000000000111: indiscrete-tail-blowup(cone-lexicographic-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1239 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare))) :=
    ⟨fact1325, fact1327, fact1331, fact1333, fact1335, fact1337, fact1339, fact1341, fact1343,
    fact1345, fact1347, fact1329, fact1330, fact1351, fact1353, fact1355, fact1357, fact1358,
    fact1362, fact1364, fact1366, fact1368, fact1370, fact1372, fact1374, fact1376, fact1378,
    fact1380, fact2733, fact2734⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1239 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ConeLexicographicSquare)) = (fun i ↦ (939535584 : Nat).testBit i.val) :=
  Core.mk_realises 939535584 (dec_false fact1325) (dec_false fact1327) (dec_false fact1331)
    (dec_false fact1333) (dec_false fact1335) (dec_true fact1337) (dec_true fact1339) (dec_true
    fact1341) (dec_false fact1343) (dec_false fact1345) (dec_true fact1347) (dec_true fact1329)
    (dec_false fact1330) (dec_true fact1351) (dec_false fact1353) (dec_false fact1355) (dec_false
    fact1357) (dec_false fact1358) (dec_false fact1362) (dec_false fact1364) (dec_false fact1366)
    (dec_false fact1368) (dec_false fact1370) (dec_false fact1372) (dec_false fact1374) (dec_false
    fact1376) (dec_false fact1378) (dec_true fact1380) (dec_true fact2733) (dec_true fact2734)

/-- Existence of the indicated topological profile. -/
theorem existsRow1239 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535584 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ConeLexicographicSquare)),
    inferInstance, realises1239⟩
-- 000000010011110000000000000111: indiscrete-loop-blowup(open-extension(cone-lexicographic-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1246 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) := ⟨fact2735, fact2736, fact2740, fact2741,
    fact2742, fact2739, fact2743, fact2744, fact2746, fact2748, fact2749, fact2750, fact2751,
    fact2752, fact2754, fact2755, fact2756, fact2757, fact2758, fact2759, fact2760, fact2761,
    fact2762, fact2763, fact2764, fact2765, fact2766, fact2769, fact2771, fact2773⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1246 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) = (fun i ↦
    (939539584 : Nat).testBit i.val) :=
  Core.mk_realises 939539584 (dec_false fact2735) (dec_false fact2736) (dec_false fact2740)
    (dec_false fact2741) (dec_false fact2742) (dec_false fact2739) (dec_false fact2743) (dec_true
    fact2744) (dec_false fact2746) (dec_false fact2748) (dec_true fact2749) (dec_true fact2750)
    (dec_true fact2751) (dec_true fact2752) (dec_false fact2754) (dec_false fact2755) (dec_false
    fact2756) (dec_false fact2757) (dec_false fact2758) (dec_false fact2759) (dec_false fact2760)
    (dec_false fact2761) (dec_false fact2762) (dec_false fact2763) (dec_false fact2764) (dec_false
    fact2765) (dec_false fact2766) (dec_true fact2769) (dec_true fact2771) (dec_true fact2773)

/-- Existence of the indicated topological profile. -/
theorem existsRow1246 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539584 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))), inferInstance, realises1246⟩
-- 000001110011110000000000000111: indiscrete-loop-blowup(cone-lexicographic-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1248 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) ∧
    (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare))) :=
    ⟨fact1416, fact1418, fact1420, fact1422, fact1424, fact1426, fact1428, fact1430, fact1432,
    fact1434, fact1436, fact1438, fact1440, fact1442, fact1444, fact1446, fact1448, fact1449,
    fact1452, fact1454, fact1456, fact1458, fact1460, fact1462, fact1464, fact1466, fact1468,
    fact1470, fact2774, fact2775⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1248 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ConeLexicographicSquare)) = (fun i ↦ (939539680 : Nat).testBit i.val) :=
  Core.mk_realises 939539680 (dec_false fact1416) (dec_false fact1418) (dec_false fact1420)
    (dec_false fact1422) (dec_false fact1424) (dec_true fact1426) (dec_true fact1428) (dec_true
    fact1430) (dec_false fact1432) (dec_false fact1434) (dec_true fact1436) (dec_true fact1438)
    (dec_true fact1440) (dec_true fact1442) (dec_false fact1444) (dec_false fact1446) (dec_false
    fact1448) (dec_false fact1449) (dec_false fact1452) (dec_false fact1454) (dec_false fact1456)
    (dec_false fact1458) (dec_false fact1460) (dec_false fact1462) (dec_false fact1464) (dec_false
    fact1466) (dec_false fact1468) (dec_true fact1470) (dec_true fact2774) (dec_true fact2775)

/-- Existence of the indicated topological profile. -/
theorem existsRow1248 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539680 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ConeLexicographicSquare)),
    inferInstance, realises1248⟩
-- 111111110011110000000000000111: cone-lexicographic-square

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1249 : (T0Space TopologyByExample.ConeLexicographicSquare) ∧ (T1Space
    TopologyByExample.ConeLexicographicSquare) ∧ (T2Space
    TopologyByExample.ConeLexicographicSquare) ∧ (T25Space
    TopologyByExample.ConeLexicographicSquare) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (RegularSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (CompletelyRegularSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (NormalSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (PreconnectedSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (LocallyConnectedSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(DiscreteTopology
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ConeLexicographicSquare)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (CompactSpace
    TopologyByExample.ConeLexicographicSquare) ∧ (ParacompactSpace
    TopologyByExample.ConeLexicographicSquare) := ⟨fact399, fact395, fact394, fact475, fact480,
    fact474, fact479, fact423, fact1257, fact1259, fact431, fact430, fact429, fact441, fact444,
    fact447, fact2778, fact503, fact2780, fact556, fact1273, fact1275, fact1272, fact1279,
    fact1281, fact1283, fact1285, fact1289, fact422, fact1278⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1249 : Core.studyRow (TopologyByExample.ConeLexicographicSquare) = (fun i ↦
    (939539711 : Nat).testBit i.val) :=
  Core.mk_realises 939539711 (dec_true fact399) (dec_true fact395) (dec_true fact394) (dec_true
    fact475) (dec_true fact480) (dec_true fact474) (dec_true fact479) (dec_true fact423) (dec_false
    fact1257) (dec_false fact1259) (dec_true fact431) (dec_true fact430) (dec_true fact429)
    (dec_true fact441) (dec_false fact444) (dec_false fact447) (dec_false fact2778) (dec_false
    fact503) (dec_false fact2780) (dec_false fact556) (dec_false fact1273) (dec_false fact1275)
    (dec_false fact1272) (dec_false fact1279) (dec_false fact1281) (dec_false fact1283) (dec_false
    fact1285) (dec_true fact1289) (dec_true fact422) (dec_true fact1278)

/-- Existence of the indicated topological profile. -/
theorem existsRow1249 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539711 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ConeLexicographicSquare), inferInstance, realises1249⟩
-- 000001110000011000000000000111: sum(continuum-cube, indiscrete-loop-blowup(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1259 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T1Space
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧ (NormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧ (CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) := ⟨fact2781,
    fact2782, fact2783, fact2784, fact2785, fact2786, fact2787, fact2788, fact2789, fact2790,
    fact2792, fact2793, fact2794, fact2795, fact2796, fact2797, fact2798, fact2799, fact2800,
    fact2801, fact2802, fact2803, fact2804, fact2805, fact2806, fact2807, fact2808, fact2809,
    fact2811, fact2812⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1259 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) = (fun i ↦
    (939548896 : Nat).testBit i.val) :=
  Core.mk_realises 939548896 (dec_false fact2781) (dec_false fact2782) (dec_false fact2783)
    (dec_false fact2784) (dec_false fact2785) (dec_true fact2786) (dec_true fact2787) (dec_true
    fact2788) (dec_false fact2789) (dec_false fact2790) (dec_false fact2792) (dec_false fact2793)
    (dec_false fact2794) (dec_true fact2795) (dec_true fact2796) (dec_false fact2797) (dec_false
    fact2798) (dec_false fact2799) (dec_false fact2800) (dec_false fact2801) (dec_false fact2802)
    (dec_false fact2803) (dec_false fact2804) (dec_false fact2805) (dec_false fact2806) (dec_false
    fact2807) (dec_false fact2808) (dec_true fact2809) (dec_true fact2811) (dec_true fact2812)

/-- Existence of the indicated topological profile. -/
theorem existsRow1259 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548896 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))), inferInstance, realises1259⟩
-- 000001110011011000000000000111: indiscrete-tail-blowup(continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1269 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube))) := ⟨fact1982, fact1984, fact1988, fact1990, fact1992,
    fact1994, fact1996, fact1998, fact2000, fact2002, fact2004, fact1986, fact1987, fact2008,
    fact2010, fact2012, fact2813, fact2814, fact2015, fact2018, fact2020, fact2022, fact2024,
    fact2026, fact2028, fact2030, fact2032, fact2034, fact2815, fact2037⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1269 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (939551968 : Nat).testBit i.val) :=
  Core.mk_realises 939551968 (dec_false fact1982) (dec_false fact1984) (dec_false fact1988)
    (dec_false fact1990) (dec_false fact1992) (dec_true fact1994) (dec_true fact1996) (dec_true
    fact1998) (dec_false fact2000) (dec_false fact2002) (dec_true fact2004) (dec_true fact1986)
    (dec_false fact1987) (dec_true fact2008) (dec_true fact2010) (dec_false fact2012) (dec_false
    fact2813) (dec_false fact2814) (dec_false fact2015) (dec_false fact2018) (dec_false fact2020)
    (dec_false fact2022) (dec_false fact2024) (dec_false fact2026) (dec_false fact2028) (dec_false
    fact2030) (dec_false fact2032) (dec_true fact2034) (dec_true fact2815) (dec_true fact2037)

/-- Existence of the indicated topological profile. -/
theorem existsRow1269 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551968 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ContinuumCube)), inferInstance,
    realises1269⟩
-- 000001110011111000000000000111: indiscrete-loop-blowup(continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1279 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) := ⟨Shared02.fact395, fact2099, fact2101, fact2103,
    fact2105, fact2107, fact2109, fact2111, Shared02.fact388, fact2114, fact2116, fact2118,
    Shared02.fact386, Shared02.fact393, Shared02.fact394, Shared02.fact389, fact2816, fact2817,
    fact2125, Shared02.fact397, fact2129, fact2131, fact2133, Shared02.fact396, fact2136, fact2138,
    fact2140, fact2142, fact2810, fact2145⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1279 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (939556064 : Nat).testBit i.val) :=
  Core.mk_realises 939556064 (dec_false Shared02.fact395) (dec_false fact2099) (dec_false fact2101)
    (dec_false fact2103) (dec_false fact2105) (dec_true fact2107) (dec_true fact2109) (dec_true
    fact2111) (dec_false Shared02.fact388) (dec_false fact2114) (dec_true fact2116) (dec_true
    fact2118) (dec_true Shared02.fact386) (dec_true Shared02.fact393) (dec_true Shared02.fact394)
    (dec_false Shared02.fact389) (dec_false fact2816) (dec_false fact2817) (dec_false fact2125)
    (dec_false Shared02.fact397) (dec_false fact2129) (dec_false fact2131) (dec_false fact2133)
    (dec_false Shared02.fact396) (dec_false fact2136) (dec_false fact2138) (dec_false fact2140)
    (dec_true fact2142) (dec_true fact2810) (dec_true fact2145)

/-- Existence of the indicated topological profile. -/
theorem existsRow1279 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939556064 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)), inferInstance,
    realises1279⟩
-- 000001110000011100000000000111: sum(continuum-cube, product(continuum-cube, indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1289 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (¬(T1Space
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))))) ∧ (¬(T2Space ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤))))) ∧ (¬(T25Space ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (RegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧ (NormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧ (CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) := ⟨fact2819, fact2821, fact2823,
    fact2825, fact2827, fact2829, fact2831, fact2833, fact2834, fact2835, fact2837, fact2838,
    fact2839, fact2841, fact2843, fact2845, fact2846, fact2851, fact2852, fact2853, fact2854,
    fact2855, fact2856, fact2857, fact2858, fact2859, fact2860, fact2862, fact2864, fact2866⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1289 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) = (fun i ↦ (939581664 :
    Nat).testBit i.val) :=
  Core.mk_realises 939581664 (dec_false fact2819) (dec_false fact2821) (dec_false fact2823)
    (dec_false fact2825) (dec_false fact2827) (dec_true fact2829) (dec_true fact2831) (dec_true
    fact2833) (dec_false fact2834) (dec_false fact2835) (dec_false fact2837) (dec_false fact2838)
    (dec_false fact2839) (dec_true fact2841) (dec_true fact2843) (dec_true fact2845) (dec_false
    fact2846) (dec_false fact2851) (dec_false fact2852) (dec_false fact2853) (dec_false fact2854)
    (dec_false fact2855) (dec_false fact2856) (dec_false fact2857) (dec_false fact2858) (dec_false
    fact2859) (dec_false fact2860) (dec_true fact2862) (dec_true fact2864) (dec_true fact2866)

/-- Existence of the indicated topological profile. -/
theorem existsRow1289 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581664 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))), inferInstance, realises1289⟩
-- 111111110000011100000000000111: sum(continuum-cube, continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1290 : (T0Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T1Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T2Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T25Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube))) ∧ (RegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (CompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube))) := ⟨fact2867, fact2868, fact2869, fact2870, fact2871,
    fact2872, fact2873, fact2874, fact2875, fact2876, fact2877, fact2878, fact2879, fact2880,
    fact2881, fact2882, fact2883, fact2885, fact2886, fact2884, fact2887, fact2888, fact2889,
    fact2890, fact2891, fact2892, fact2893, fact2894, fact2895, fact2896⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1290 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (939581695 : Nat).testBit i.val) :=
  Core.mk_realises 939581695 (dec_true fact2867) (dec_true fact2868) (dec_true fact2869) (dec_true
    fact2870) (dec_true fact2871) (dec_true fact2872) (dec_true fact2873) (dec_true fact2874)
    (dec_false fact2875) (dec_false fact2876) (dec_false fact2877) (dec_false fact2878) (dec_false
    fact2879) (dec_true fact2880) (dec_true fact2881) (dec_true fact2882) (dec_false fact2883)
    (dec_false fact2885) (dec_false fact2886) (dec_false fact2884) (dec_false fact2887) (dec_false
    fact2888) (dec_false fact2889) (dec_false fact2890) (dec_false fact2891) (dec_false fact2892)
    (dec_false fact2893) (dec_true fact2894) (dec_true fact2895) (dec_true fact2896)

/-- Existence of the indicated topological profile. -/
theorem existsRow1290 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581695 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.ContinuumCube)), inferInstance,
    realises1290⟩
-- 000000010011111100000000000111: wedge(continuum-cube, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1302 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))
    ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))
    ∧ (CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) := ⟨fact2897, fact2898, fact2899,
    fact2900, fact2901, fact2902, fact2903, fact2904, fact2905, fact2906, fact2907, fact2908,
    fact2909, fact2910, fact2911, fact2912, fact2913, fact2914, fact2915, fact2916, fact2917,
    fact2918, fact2919, fact2920, fact2921, fact2922, fact2923, fact2924, fact2925, fact2926⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1302 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))
    = (fun i ↦ (939588736 : Nat).testBit i.val) :=
  Core.mk_realises 939588736 (dec_false fact2897) (dec_false fact2898) (dec_false fact2899)
    (dec_false fact2900) (dec_false fact2901) (dec_false fact2902) (dec_false fact2903) (dec_true
    fact2904) (dec_false fact2905) (dec_false fact2906) (dec_true fact2907) (dec_true fact2908)
    (dec_true fact2909) (dec_true fact2910) (dec_true fact2911) (dec_true fact2912) (dec_false
    fact2913) (dec_false fact2914) (dec_false fact2915) (dec_false fact2916) (dec_false fact2917)
    (dec_false fact2918) (dec_false fact2919) (dec_false fact2920) (dec_false fact2921) (dec_false
    fact2922) (dec_false fact2923) (dec_true fact2924) (dec_true fact2925) (dec_true fact2926)

/-- Existence of the indicated topological profile. -/
theorem existsRow1302 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588736 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1302⟩
-- 100000010011111100000000000111: wedge(continuum-cube, open-extension(continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1303 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)))) := ⟨fact2927, fact2928,
    fact2929, fact2930, fact2931, fact2932, fact2933, fact2934, fact2935, fact2936, fact2937,
    fact2938, fact2939, fact2940, fact2941, fact2942, fact2944, fact2945, fact2946, fact2947,
    fact2948, fact2949, fact2950, fact2951, fact2952, fact2953, fact2954, fact2955, fact2956,
    fact2957⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1303 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) = (fun i ↦ (939588737 : Nat).testBit i.val) :=
  Core.mk_realises 939588737 (dec_true fact2927) (dec_false fact2928) (dec_false fact2929)
    (dec_false fact2930) (dec_false fact2931) (dec_false fact2932) (dec_false fact2933) (dec_true
    fact2934) (dec_false fact2935) (dec_false fact2936) (dec_true fact2937) (dec_true fact2938)
    (dec_true fact2939) (dec_true fact2940) (dec_true fact2941) (dec_true fact2942) (dec_false
    fact2944) (dec_false fact2945) (dec_false fact2946) (dec_false fact2947) (dec_false fact2948)
    (dec_false fact2949) (dec_false fact2950) (dec_false fact2951) (dec_false fact2952) (dec_false
    fact2953) (dec_false fact2954) (dec_true fact2955) (dec_true fact2956) (dec_true fact2957)

/-- Existence of the indicated topological profile. -/
theorem existsRow1303 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588737 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))), inferInstance,
    realises1303⟩
-- 000001110011111100000000000111: product(continuum-cube, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1304 : (¬(T0Space ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube) × (WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ContinuumCube) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) ∧ (CompactSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤))) := ⟨fact2818, fact2820, fact2822,
    fact2824, fact2826, fact2828, fact2830, fact2832, fact2958, fact2959, fact2960, fact2961,
    fact2962, fact2840, fact2842, fact2844, fact2963, fact2964, fact2965, fact2966, fact2967,
    fact2968, fact2969, fact2970, fact2971, fact2972, fact2973, fact2861, fact2863, fact2865⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1304 : Core.studyRow ((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)) =
    (fun i ↦ (939588832 : Nat).testBit i.val) :=
  Core.mk_realises 939588832 (dec_false fact2818) (dec_false fact2820) (dec_false fact2822)
    (dec_false fact2824) (dec_false fact2826) (dec_true fact2828) (dec_true fact2830) (dec_true
    fact2832) (dec_false fact2958) (dec_false fact2959) (dec_true fact2960) (dec_true fact2961)
    (dec_true fact2962) (dec_true fact2840) (dec_true fact2842) (dec_true fact2844) (dec_false
    fact2963) (dec_false fact2964) (dec_false fact2965) (dec_false fact2966) (dec_false fact2967)
    (dec_false fact2968) (dec_false fact2969) (dec_false fact2970) (dec_false fact2971) (dec_false
    fact2972) (dec_false fact2973) (dec_true fact2861) (dec_true fact2863) (dec_true fact2865)

/-- Existence of the indicated topological profile. -/
theorem existsRow1304 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588832 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) × (WithTopology Bool ⊤)), inferInstance, realises1304⟩
-- 111111110011111100000000000111: continuum-cube

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1305 : (T0Space TopologyByExample.ContinuumCube) ∧ (T1Space
    TopologyByExample.ContinuumCube) ∧ (T2Space TopologyByExample.ContinuumCube) ∧ (T25Space
    TopologyByExample.ContinuumCube) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ContinuumCube) ∧ (RegularSpace TopologyByExample.ContinuumCube) ∧
    (CompletelyRegularSpace TopologyByExample.ContinuumCube) ∧ (NormalSpace
    TopologyByExample.ContinuumCube) ∧ (¬(CompletelyNormalSpace TopologyByExample.ContinuumCube)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.ContinuumCube)) ∧ (PreconnectedSpace
    TopologyByExample.ContinuumCube) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ContinuumCube) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.ContinuumCube) ∧ (LocallyConnectedSpace TopologyByExample.ContinuumCube) ∧
    (LocallyPathConnectedSpace TopologyByExample.ContinuumCube) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.ContinuumCube) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.ContinuumCube)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.ContinuumCube)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.ContinuumCube)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.ContinuumCube)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.ContinuumCube)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ContinuumCube)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.ContinuumCube)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.ContinuumCube)) ∧ (¬(DiscreteTopology
    TopologyByExample.ContinuumCube)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ContinuumCube)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ContinuumCube)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ContinuumCube) ∧ (CompactSpace TopologyByExample.ContinuumCube) ∧
    (ParacompactSpace TopologyByExample.ContinuumCube) := ⟨Shared01.fact657, Shared02.fact382,
    Shared02.fact381, Shared00.fact270, Shared00.fact254, Shared00.fact266, Shared00.fact243,
    Shared00.fact260, Shared02.fact387, Shared00.fact238, Shared00.fact245, Shared00.fact244,
    Shared02.fact385, Shared02.fact392, Shared02.fact391, Shared02.fact390, fact2974,
    Shared00.fact263, Shared00.fact262, Shared00.fact268, Shared00.fact267, Shared00.fact269,
    Shared00.fact271, Shared01.fact653, Shared00.fact251, Shared00.fact239, Shared00.fact240,
    Shared00.fact248, Shared01.fact651, Shared00.fact264⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1305 : Core.studyRow (TopologyByExample.ContinuumCube) = (fun i ↦ (939588863 :
    Nat).testBit i.val) :=
  Core.mk_realises 939588863 (dec_true Shared01.fact657) (dec_true Shared02.fact382) (dec_true
    Shared02.fact381) (dec_true Shared00.fact270) (dec_true Shared00.fact254) (dec_true
    Shared00.fact266) (dec_true Shared00.fact243) (dec_true Shared00.fact260) (dec_false
    Shared02.fact387) (dec_false Shared00.fact238) (dec_true Shared00.fact245) (dec_true
    Shared00.fact244) (dec_true Shared02.fact385) (dec_true Shared02.fact392) (dec_true
    Shared02.fact391) (dec_true Shared02.fact390) (dec_false fact2974) (dec_false Shared00.fact263)
    (dec_false Shared00.fact262) (dec_false Shared00.fact268) (dec_false Shared00.fact267)
    (dec_false Shared00.fact269) (dec_false Shared00.fact271) (dec_false Shared01.fact653)
    (dec_false Shared00.fact251) (dec_false Shared00.fact239) (dec_false Shared00.fact240)
    (dec_true Shared00.fact248) (dec_true Shared01.fact651) (dec_true Shared00.fact264)

/-- Existence of the indicated topological profile. -/
theorem existsRow1305 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588863 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ContinuumCube), inferInstance, realises1305⟩
-- 100000010011110000100000000111: open-extension(cone-lexicographic-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1343 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare))) := ⟨fact524, fact527, fact530, fact533, fact536,
    fact539, fact542, fact545, fact2745, fact2747, fact550, fact553, fact557, fact560, fact2753,
    fact2975, fact2976, fact2977, fact2978, fact2979, fact2980, fact2981, fact2982, fact2983,
    fact2984, fact2985, fact2986, fact2768, fact2770, fact2772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1343 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) = (fun i ↦ (939801729 : Nat).testBit i.val) :=
  Core.mk_realises 939801729 (dec_true fact524) (dec_false fact527) (dec_false fact530) (dec_false
    fact533) (dec_false fact536) (dec_false fact539) (dec_false fact542) (dec_true fact545)
    (dec_false fact2745) (dec_false fact2747) (dec_true fact550) (dec_true fact553) (dec_true
    fact557) (dec_true fact560) (dec_false fact2753) (dec_false fact2975) (dec_false fact2976)
    (dec_false fact2977) (dec_true fact2978) (dec_false fact2979) (dec_false fact2980) (dec_false
    fact2981) (dec_false fact2982) (dec_false fact2983) (dec_false fact2984) (dec_false fact2985)
    (dec_false fact2986) (dec_true fact2768) (dec_true fact2770) (dec_true fact2772)

/-- Existence of the indicated topological profile. -/
theorem existsRow1343 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801729 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare)), inferInstance,
    realises1343⟩
-- 111111111100000000011111011111: one-point-compactification(discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1444 : (T0Space (OnePoint (ℕ))) ∧ (T1Space (OnePoint (ℕ))) ∧ (T2Space (OnePoint
    (ℕ))) ∧ (T25Space (OnePoint (ℕ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace (OnePoint
    (ℕ))) ∧ (RegularSpace (OnePoint (ℕ))) ∧ (CompletelyRegularSpace (OnePoint (ℕ))) ∧ (NormalSpace
    (OnePoint (ℕ))) ∧ (CompletelyNormalSpace (OnePoint (ℕ))) ∧ (PerfectlyNormalSpace (OnePoint
    (ℕ))) ∧ (¬(PreconnectedSpace (OnePoint (ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (OnePoint (ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (OnePoint (ℕ)))) ∧
    (¬(LocallyConnectedSpace (OnePoint (ℕ)))) ∧ (¬(LocallyPathConnectedSpace (OnePoint (ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint (ℕ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (OnePoint (ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (OnePoint (ℕ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (OnePoint (ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (OnePoint (ℕ))) ∧ (TotallyDisconnectedSpace
    (OnePoint (ℕ))) ∧ (TotallySeparatedSpace (OnePoint (ℕ))) ∧ (ZeroDimensionalSpace (OnePoint
    (ℕ))) ∧ (TopologyByExample.ScatteredSpace (OnePoint (ℕ))) ∧ (¬(DiscreteTopology (OnePoint
    (ℕ)))) ∧ (TopologicalSpace.MetrizableSpace (OnePoint (ℕ))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace (OnePoint (ℕ))) ∧
    (TopologyByExample.CountablyMetacompactSpace (OnePoint (ℕ))) ∧ (CompactSpace (OnePoint (ℕ))) ∧
    (ParacompactSpace (OnePoint (ℕ))) := ⟨fact2609, fact2611, fact2614, fact2616, fact2619,
    fact2621, fact2618, fact2624, fact2626, fact2629, fact2987, fact2989, fact2990, fact2641,
    fact2644, fact2643, fact2991, fact2992, fact2997, fact2653, fact2632, fact2656, fact2655,
    fact2631, fact2634, fact2661, fact2664, fact2667, fact2648, fact2649⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1444 : Core.studyRow (OnePoint (ℕ)) = (fun i ↦ (1056441343 : Nat).testBit i.val) :=
  Core.mk_realises 1056441343 (dec_true fact2609) (dec_true fact2611) (dec_true fact2614) (dec_true
    fact2616) (dec_true fact2619) (dec_true fact2621) (dec_true fact2618) (dec_true fact2624)
    (dec_true fact2626) (dec_true fact2629) (dec_false fact2987) (dec_false fact2989) (dec_false
    fact2990) (dec_false fact2641) (dec_false fact2644) (dec_false fact2643) (dec_false fact2991)
    (dec_false fact2992) (dec_false fact2997) (dec_true fact2653) (dec_true fact2632) (dec_true
    fact2656) (dec_true fact2655) (dec_true fact2631) (dec_false fact2634) (dec_true fact2661)
    (dec_true fact2664) (dec_true fact2667) (dec_true fact2648) (dec_true fact2649)

/-- Existence of the indicated topological profile. -/
theorem existsRow1444 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1056441343 : Nat).testBit i.val) :=
  ⟨(OnePoint (ℕ)), inferInstance, realises1444⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03
