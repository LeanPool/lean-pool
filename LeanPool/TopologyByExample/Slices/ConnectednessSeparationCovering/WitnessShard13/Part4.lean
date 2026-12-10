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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Spaces.RefinedErdosInfinity
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionBernstein
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionCantor
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionOmegaOne
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RoyLattice
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CardinalitySpaceCoverage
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
import LeanPool.TopologyByExample.Theorems.HereditarilyConnectedDispersion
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
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.PrueferPart01
import LeanPool.TopologyByExample.Theorems.RayExtensions
import LeanPool.TopologyByExample.Theorems.RealRayArcs
import LeanPool.TopologyByExample.Theorems.Realcompact
public import LeanPool.TopologyByExample.Theorems.RightOrderSourceRepresentatives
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Existence of the indicated topological profile. -/
theorem existsRow181 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57473
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises181⟩
-- 000001110000011100000000000000: sum(double-pointed-reals, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness182 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace))))
    ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) := ⟨fact1170, fact1171, fact1172,
    fact1173, fact1174, fact1175, fact1176, fact1177, fact1178, fact1179, fact1180, fact1181,
    fact1182, fact1183, fact1184, fact1185, fact1186, fact1188, fact1189, fact1190, fact1191,
    fact1192, fact1193, fact1194, fact1195, fact1196, fact1197, fact1198, fact1199, fact1200⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises182 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)) = (fun i ↦ (57568 : Nat).testBit i.val) :=
  Core.mk_realises 57568 (dec_false fact1170) (dec_false fact1171) (dec_false fact1172) (dec_false
    fact1173) (dec_false fact1174) (dec_true fact1175) (dec_true fact1176) (dec_true fact1177)
    (dec_false fact1178) (dec_false fact1179) (dec_false fact1180) (dec_false fact1181) (dec_false
    fact1182) (dec_true fact1183) (dec_true fact1184) (dec_true fact1185) (dec_false fact1186)
    (dec_false fact1188) (dec_false fact1189) (dec_false fact1190) (dec_false fact1191) (dec_false
    fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false fact1195) (dec_false fact1196)
    (dec_false fact1197) (dec_false fact1198) (dec_false fact1199) (dec_false fact1200)

/-- Existence of the indicated topological profile. -/
theorem existsRow182 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57568
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)), inferInstance, realises182⟩
-- 000000011000011100000000000000: sum(double-pointed-reals, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness184 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))
    ∧ (CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper
    ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℝ)))) := ⟨fact1201, fact1202, fact1203, fact1204, fact1205, fact1206,
    fact1207, fact1208, fact1209, fact1210, fact1211, fact1212, fact1213, fact1214, fact1215,
    fact1216, fact1217, fact1219, fact1220, fact1221, fact1222, fact1223, fact1224, fact1225,
    fact1226, fact1227, fact1228, fact1229, fact1230, fact1231⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises184 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)) = (fun i
    ↦ (57728 : Nat).testBit i.val) :=
  Core.mk_realises 57728 (dec_false fact1201) (dec_false fact1202) (dec_false fact1203) (dec_false
    fact1204) (dec_false fact1205) (dec_false fact1206) (dec_false fact1207) (dec_true fact1208)
    (dec_true fact1209) (dec_false fact1210) (dec_false fact1211) (dec_false fact1212) (dec_false
    fact1213) (dec_true fact1214) (dec_true fact1215) (dec_true fact1216) (dec_false fact1217)
    (dec_false fact1219) (dec_false fact1220) (dec_false fact1221) (dec_false fact1222) (dec_false
    fact1223) (dec_false fact1224) (dec_false fact1225) (dec_false fact1226) (dec_false fact1227)
    (dec_false fact1228) (dec_false fact1229) (dec_false fact1230) (dec_false fact1231)

/-- Existence of the indicated topological profile. -/
theorem existsRow184 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57728
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises184⟩
-- 100000011000011100000000000000: sum(right-order-reals, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness185 : (T0Space ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))) ∧ (¬(T1Space
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(T25Space ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(CompletelyRegularSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (NormalSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))) ∧ (CompletelyNormalSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))) ∧ (¬(PerfectlyNormalSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper
    ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧ (LocallyConnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))) ∧ (LocallyPathConnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℝ) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(ParacompactSpace ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact1232,
    fact1233, fact1234, fact1235, fact1236, fact1237, fact1238, fact1239, fact1240, fact1241,
    fact1242, fact1243, fact1244, fact1245, fact1246, fact1247, fact1248, fact1249, fact1250,
    fact1251, fact1252, fact1253, fact1254, fact1255, fact1256, fact1257, fact1258, fact1259,
    fact1260, fact1261⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises185 : Core.studyRow ((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)) = (fun i ↦
    (57729 : Nat).testBit i.val) :=
  Core.mk_realises 57729 (dec_true fact1232) (dec_false fact1233) (dec_false fact1234) (dec_false
    fact1235) (dec_false fact1236) (dec_false fact1237) (dec_false fact1238) (dec_true fact1239)
    (dec_true fact1240) (dec_false fact1241) (dec_false fact1242) (dec_false fact1243) (dec_false
    fact1244) (dec_true fact1245) (dec_true fact1246) (dec_true fact1247) (dec_false fact1248)
    (dec_false fact1249) (dec_false fact1250) (dec_false fact1251) (dec_false fact1252) (dec_false
    fact1253) (dec_false fact1254) (dec_false fact1255) (dec_false fact1256) (dec_false fact1257)
    (dec_false fact1258) (dec_false fact1259) (dec_false fact1260) (dec_false fact1261)

/-- Existence of the indicated topological profile. -/
theorem existsRow185 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57729
    : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℝ) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises185⟩
-- 100000000011111100000000000000: product(half-disc, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness192 : (T0Space ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(NormalSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (PreconnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ))) ∧ (LocallyConnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper
    ℝ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)))) :=
    ⟨fact1262, fact1263, fact1264, fact1265, fact1266, fact1267, fact1268, fact1269, fact1270,
    fact1271, fact1272, fact1273, fact1274, fact1275, fact1276, fact1277, fact1279, fact1280,
    fact1281, fact1282, fact1283, fact1284, fact1285, fact1286, fact1287, fact1288, fact1289,
    fact1290, fact1291, fact1292⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises192 : Core.studyRow ((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)) = (fun
    i ↦ (64513 : Nat).testBit i.val) :=
  Core.mk_realises 64513 (dec_true fact1262) (dec_false fact1263) (dec_false fact1264) (dec_false
    fact1265) (dec_false fact1266) (dec_false fact1267) (dec_false fact1268) (dec_false fact1269)
    (dec_false fact1270) (dec_false fact1271) (dec_true fact1272) (dec_true fact1273) (dec_true
    fact1274) (dec_true fact1275) (dec_true fact1276) (dec_true fact1277) (dec_false fact1279)
    (dec_false fact1280) (dec_false fact1281) (dec_false fact1282) (dec_false fact1283) (dec_false
    fact1284) (dec_false fact1285) (dec_false fact1286) (dec_false fact1287) (dec_false fact1288)
    (dec_false fact1289) (dec_false fact1290) (dec_false fact1291) (dec_false fact1292)

/-- Existence of the indicated topological profile. -/
theorem existsRow192 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64513
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) × (Topology.WithUpper ℝ)), inferInstance, realises192⟩
-- 000001100011111100000000000000: product(indiscrete-pair, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness200 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧ (CompletelyRegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (PreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.ArcConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧ (LocallyConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧ (LocallyPathConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RealsContinuumPower))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology ((WithTopology Bool
    ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)))) := ⟨fact1293, fact1294,
    fact1295, fact1296, fact1297, fact1298, fact1299, fact1300, fact1301, fact1302, fact1303,
    fact1304, fact1305, fact1306, fact1307, fact1308, fact1309, fact1310, fact1311, fact1312,
    fact1313, fact1314, fact1315, fact1316, fact1317, fact1318, fact1319, fact1320, fact1321,
    fact1322⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises200 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (64608 : Nat).testBit i.val) :=
  Core.mk_realises 64608 (dec_false fact1293) (dec_false fact1294) (dec_false fact1295) (dec_false
    fact1296) (dec_false fact1297) (dec_true fact1298) (dec_true fact1299) (dec_false fact1300)
    (dec_false fact1301) (dec_false fact1302) (dec_true fact1303) (dec_true fact1304) (dec_true
    fact1305) (dec_true fact1306) (dec_true fact1307) (dec_true fact1308) (dec_false fact1309)
    (dec_false fact1310) (dec_false fact1311) (dec_false fact1312) (dec_false fact1313) (dec_false
    fact1314) (dec_false fact1315) (dec_false fact1316) (dec_false fact1317) (dec_false fact1318)
    (dec_false fact1319) (dec_false fact1320) (dec_false fact1321) (dec_false fact1322)

/-- Existence of the indicated topological profile. -/
theorem existsRow200 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64608
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.RealsContinuumPower)), inferInstance, realises200⟩
-- 111111100011111100000000000000: reals-continuum-power

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness201 : (T0Space TopologyByExample.RealsContinuumPower) ∧ (T1Space
    TopologyByExample.RealsContinuumPower) ∧ (T2Space TopologyByExample.RealsContinuumPower) ∧
    (T25Space TopologyByExample.RealsContinuumPower) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RealsContinuumPower) ∧
    (RegularSpace TopologyByExample.RealsContinuumPower) ∧ (CompletelyRegularSpace
    TopologyByExample.RealsContinuumPower) ∧ (¬(NormalSpace TopologyByExample.RealsContinuumPower))
    ∧ (¬(CompletelyNormalSpace TopologyByExample.RealsContinuumPower)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RealsContinuumPower)) ∧ (PreconnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (LocallyConnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (LocallyPathConnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RealsContinuumPower) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(DiscreteTopology
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(CompactSpace
    TopologyByExample.RealsContinuumPower)) ∧ (¬(ParacompactSpace
    TopologyByExample.RealsContinuumPower)) := ⟨Shared00.fact976, Shared00.fact975,
    Shared00.fact967, Shared00.fact985, Shared00.fact977, Shared00.fact983, Shared00.fact970,
    fact409, fact412, fact415, Shared00.fact971, Shared00.fact968, Shared00.fact969,
    Shared00.fact982, Shared00.fact980, Shared00.fact981, fact1323, fact1324, fact64, fact54,
    fact58, fact60, fact702, fact65, Shared00.fact974, fact1132, fact1134, Shared00.fact972,
    fact449, fact452⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises201 : Core.studyRow (TopologyByExample.RealsContinuumPower) = (fun i ↦ (64639 :
    Nat).testBit i.val) :=
  Core.mk_realises 64639 (dec_true Shared00.fact976) (dec_true Shared00.fact975) (dec_true
    Shared00.fact967) (dec_true Shared00.fact985) (dec_true Shared00.fact977) (dec_true
    Shared00.fact983) (dec_true Shared00.fact970) (dec_false fact409) (dec_false fact412)
    (dec_false fact415) (dec_true Shared00.fact971) (dec_true Shared00.fact968) (dec_true
    Shared00.fact969) (dec_true Shared00.fact982) (dec_true Shared00.fact980) (dec_true
    Shared00.fact981) (dec_false fact1323) (dec_false fact1324) (dec_false fact64) (dec_false
    fact54) (dec_false fact58) (dec_false fact60) (dec_false fact702) (dec_false fact65) (dec_false
    Shared00.fact974) (dec_false fact1132) (dec_false fact1134) (dec_false Shared00.fact972)
    (dec_false fact449) (dec_false fact452)

/-- Existence of the indicated topological profile. -/
theorem existsRow201 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64639
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RealsContinuumPower), inferInstance, realises201⟩
-- 100000010011111100000000000000: wedge(right-order-unit-interval, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness203 : (T0Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ)
    1)) (TopologyByExample.RudinArcSpace))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ)
    1)) (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper (Icc (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)))) := ⟨fact1325,
    fact1326, fact1327, fact1328, fact1329, fact1330, fact1331, fact1332, fact1333, fact1334,
    fact1335, fact1336, fact1337, fact1338, fact1339, fact1340, fact1343, fact1344, fact1345,
    fact1346, fact1348, fact1350, fact1352, fact1353, fact1354, fact1356, fact1358, fact1359,
    fact1360, fact1361⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises203 : Core.studyRow (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.RudinArcSpace)) = (fun i ↦ (64641 : Nat).testBit i.val) :=
  Core.mk_realises 64641 (dec_true fact1325) (dec_false fact1326) (dec_false fact1327) (dec_false
    fact1328) (dec_false fact1329) (dec_false fact1330) (dec_false fact1331) (dec_true fact1332)
    (dec_false fact1333) (dec_false fact1334) (dec_true fact1335) (dec_true fact1336) (dec_true
    fact1337) (dec_true fact1338) (dec_true fact1339) (dec_true fact1340) (dec_false fact1343)
    (dec_false fact1344) (dec_false fact1345) (dec_false fact1346) (dec_false fact1348) (dec_false
    fact1350) (dec_false fact1352) (dec_false fact1353) (dec_false fact1354) (dec_false fact1356)
    (dec_false fact1358) (dec_false fact1359) (dec_false fact1360) (dec_false fact1361)

/-- Existence of the indicated topological profile. -/
theorem existsRow203 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64641
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.RudinArcSpace)), inferInstance, realises203⟩
-- 000001110011111100000000000000: product(indiscrete-pair, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness204 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (RegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RudinArcSpace)))) := ⟨fact1362, fact1363, fact1364, fact1365, fact1366,
    fact1367, fact1368, fact1369, fact1370, fact1371, fact1372, fact1373, fact1374, fact1375,
    fact1376, fact1377, fact1379, fact1380, fact1381, fact1382, fact1383, fact1384, fact1385,
    fact1386, fact1387, fact1388, fact1389, fact1390, fact1391, fact1392⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises204 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)) =
    (fun i ↦ (64736 : Nat).testBit i.val) :=
  Core.mk_realises 64736 (dec_false fact1362) (dec_false fact1363) (dec_false fact1364) (dec_false
    fact1365) (dec_false fact1366) (dec_true fact1367) (dec_true fact1368) (dec_true fact1369)
    (dec_false fact1370) (dec_false fact1371) (dec_true fact1372) (dec_true fact1373) (dec_true
    fact1374) (dec_true fact1375) (dec_true fact1376) (dec_true fact1377) (dec_false fact1379)
    (dec_false fact1380) (dec_false fact1381) (dec_false fact1382) (dec_false fact1383) (dec_false
    fact1384) (dec_false fact1385) (dec_false fact1386) (dec_false fact1387) (dec_false fact1388)
    (dec_false fact1389) (dec_false fact1390) (dec_false fact1391) (dec_false fact1392)

/-- Existence of the indicated topological profile. -/
theorem existsRow204 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64736
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.RudinArcSpace)), inferInstance, realises204⟩
-- 111111110011111100000000000000: rudin-arc-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness205 : (T0Space TopologyByExample.RudinArcSpace) ∧ (T1Space
    TopologyByExample.RudinArcSpace) ∧ (T2Space TopologyByExample.RudinArcSpace) ∧ (T25Space
    TopologyByExample.RudinArcSpace) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RudinArcSpace) ∧ (RegularSpace TopologyByExample.RudinArcSpace) ∧
    (CompletelyRegularSpace TopologyByExample.RudinArcSpace) ∧ (NormalSpace
    TopologyByExample.RudinArcSpace) ∧ (¬(CompletelyNormalSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.RudinArcSpace)) ∧ (PreconnectedSpace
    TopologyByExample.RudinArcSpace) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RudinArcSpace) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.RudinArcSpace) ∧ (LocallyConnectedSpace TopologyByExample.RudinArcSpace) ∧
    (LocallyPathConnectedSpace TopologyByExample.RudinArcSpace) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.RudinArcSpace) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.RudinArcSpace)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.RudinArcSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RudinArcSpace)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.RudinArcSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.RudinArcSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RudinArcSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RudinArcSpace)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RudinArcSpace)) ∧ (¬(CompactSpace TopologyByExample.RudinArcSpace)) ∧
    (¬(ParacompactSpace TopologyByExample.RudinArcSpace)) := ⟨Shared01.fact990, Shared01.fact367,
    Shared01.fact366, Shared01.fact1001, Shared01.fact991, Shared01.fact409, Shared01.fact389,
    Shared01.fact387, Shared01.fact381, Shared01.fact382, Shared01.fact370, Shared01.fact372,
    Shared01.fact373, Shared01.fact402, Shared01.fact371, Shared01.fact994, fact1393,
    Shared01.fact992, Shared01.fact997, Shared01.fact999, Shared01.fact998, Shared01.fact1000,
    Shared01.fact1002, Shared01.fact995, Shared01.fact989, Shared01.fact986, Shared01.fact987,
    Shared01.fact376, Shared01.fact379, Shared01.fact406⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises205 : Core.studyRow (TopologyByExample.RudinArcSpace) = (fun i ↦ (64767 :
    Nat).testBit i.val) :=
  Core.mk_realises 64767 (dec_true Shared01.fact990) (dec_true Shared01.fact367) (dec_true
    Shared01.fact366) (dec_true Shared01.fact1001) (dec_true Shared01.fact991) (dec_true
    Shared01.fact409) (dec_true Shared01.fact389) (dec_true Shared01.fact387) (dec_false
    Shared01.fact381) (dec_false Shared01.fact382) (dec_true Shared01.fact370) (dec_true
    Shared01.fact372) (dec_true Shared01.fact373) (dec_true Shared01.fact402) (dec_true
    Shared01.fact371) (dec_true Shared01.fact994) (dec_false fact1393) (dec_false Shared01.fact992)
    (dec_false Shared01.fact997) (dec_false Shared01.fact999) (dec_false Shared01.fact998)
    (dec_false Shared01.fact1000) (dec_false Shared01.fact1002) (dec_false Shared01.fact995)
    (dec_false Shared01.fact989) (dec_false Shared01.fact986) (dec_false Shared01.fact987)
    (dec_false Shared01.fact376) (dec_false Shared01.fact379) (dec_false Shared01.fact406)

/-- Existence of the indicated topological profile. -/
theorem existsRow205 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64767
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RudinArcSpace), inferInstance, realises205⟩
-- 111100000010000000100000000000: wedge(hewitt-condensed-rudin-arc, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness217 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)))) :=
    ⟨fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1400, fact1401, fact1402,
    fact1403, fact1404, fact1405, fact1406, fact1407, fact1408, fact1409, fact1410, fact1411,
    fact1412, fact1413, fact1414, fact1415, fact1416, fact1417, fact1418, fact1419, fact1420,
    fact1421, fact1422, fact1423⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises217 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.RoyLattice.Space)) = (fun i ↦
    (263183 : Nat).testBit i.val) :=
  Core.mk_realises 263183 (dec_true fact1394) (dec_true fact1395) (dec_true fact1396) (dec_true
    fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false fact1400) (dec_false fact1401)
    (dec_false fact1402) (dec_false fact1403) (dec_true fact1404) (dec_false fact1405) (dec_false
    fact1406) (dec_false fact1407) (dec_false fact1408) (dec_false fact1409) (dec_false fact1410)
    (dec_false fact1411) (dec_true fact1412) (dec_false fact1413) (dec_false fact1414) (dec_false
    fact1415) (dec_false fact1416) (dec_false fact1417) (dec_false fact1418) (dec_false fact1419)
    (dec_false fact1420) (dec_false fact1421) (dec_false fact1422) (dec_false fact1423)

/-- Existence of the indicated topological profile. -/
theorem existsRow217 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263183
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises217⟩
-- 100000010011000000100000000000: product(integer-broom, right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness225 : (T0Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(T1Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (PreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact1424, fact1426,
    fact1427, fact1428, fact1429, fact1430, fact1431, fact1433, fact1434, fact1435, fact1436,
    fact1437, fact1442, fact1443, fact1444, fact1445, fact1446, fact1447, fact1448, fact1449,
    fact1450, fact1451, fact1452, fact1453, fact1440, fact1454, fact1455, fact1456, fact1457,
    fact1458⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises225 : Core.studyRow ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ))
    = (fun i ↦ (265345 : Nat).testBit i.val) :=
  Core.mk_realises 265345 (dec_true fact1424) (dec_false fact1426) (dec_false fact1427) (dec_false
    fact1428) (dec_false fact1429) (dec_false fact1430) (dec_false fact1431) (dec_true fact1433)
    (dec_false fact1434) (dec_false fact1435) (dec_true fact1436) (dec_true fact1437) (dec_false
    fact1442) (dec_false fact1443) (dec_false fact1444) (dec_false fact1445) (dec_false fact1446)
    (dec_false fact1447) (dec_true fact1448) (dec_false fact1449) (dec_false fact1450) (dec_false
    fact1451) (dec_false fact1452) (dec_false fact1453) (dec_false fact1440) (dec_false fact1454)
    (dec_false fact1455) (dec_false fact1456) (dec_false fact1457) (dec_false fact1458)

/-- Existence of the indicated topological profile. -/
theorem existsRow225 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265345
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises225⟩
-- 100000011011000000100000000000: reverse-nat-extension-cantor

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness227 : (T0Space TopologyByExample.ReverseNatExtensionCantor) ∧ (¬(T1Space
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(T2Space
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(T25Space
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(RegularSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (NormalSpace
    TopologyByExample.ReverseNatExtensionCantor) ∧ (CompletelyNormalSpace
    TopologyByExample.ReverseNatExtensionCantor) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (PreconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ReverseNatExtensionCantor)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.ReverseNatExtensionCantor))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(DiscreteTopology TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.ReverseNatExtensionCantor)) ∧
    (¬(CompactSpace TopologyByExample.ReverseNatExtensionCantor)) ∧ (¬(ParacompactSpace
    TopologyByExample.ReverseNatExtensionCantor)) := ⟨fact1459, fact1465, fact1468, fact1469,
    fact1473, fact1474, fact1475, fact1477, fact1476, fact1478, fact1479, fact1466, fact1467,
    fact1480, fact1481, fact1482, fact1471, fact1483, fact1470, fact1484, fact1485, fact1486,
    fact1488, fact1489, fact1490, fact1491, fact1492, fact1462, fact1493, fact1494⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises227 : Core.studyRow (TopologyByExample.ReverseNatExtensionCantor) = (fun i ↦
    (265601 : Nat).testBit i.val) :=
  Core.mk_realises 265601 (dec_true fact1459) (dec_false fact1465) (dec_false fact1468) (dec_false
    fact1469) (dec_false fact1473) (dec_false fact1474) (dec_false fact1475) (dec_true fact1477)
    (dec_true fact1476) (dec_false fact1478) (dec_true fact1479) (dec_true fact1466) (dec_false
    fact1467) (dec_false fact1480) (dec_false fact1481) (dec_false fact1482) (dec_false fact1471)
    (dec_false fact1483) (dec_true fact1470) (dec_false fact1484) (dec_false fact1485) (dec_false
    fact1486) (dec_false fact1488) (dec_false fact1489) (dec_false fact1490) (dec_false fact1491)
    (dec_false fact1492) (dec_false fact1462) (dec_false fact1493) (dec_false fact1494)

/-- Existence of the indicated topological profile. -/
theorem existsRow227 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265601
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ReverseNatExtensionCantor), inferInstance, realises227⟩
-- 100000000011100000100000000000: product(hewitt-condensed-comb, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness229 : (T0Space ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))
    ∧ (¬(T1Space ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedComb)
    × (Topology.WithUpper ℝ)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (PreconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)))) := ⟨fact1495, fact1497,
    fact1498, fact1499, fact1500, fact1501, fact1502, fact1503, fact1504, fact1505, fact1506,
    fact1507, fact1508, fact1509, fact1510, fact1511, fact1512, fact1513, fact1514, fact1515,
    fact1516, fact1517, fact1518, fact1519, fact1520, fact1521, fact1522, fact1523, fact1524,
    fact1525⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises229 : Core.studyRow ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper
    ℝ)) = (fun i ↦ (269313 : Nat).testBit i.val) :=
  Core.mk_realises 269313 (dec_true fact1495) (dec_false fact1497) (dec_false fact1498) (dec_false
    fact1499) (dec_false fact1500) (dec_false fact1501) (dec_false fact1502) (dec_false fact1503)
    (dec_false fact1504) (dec_false fact1505) (dec_true fact1506) (dec_true fact1507) (dec_true
    fact1508) (dec_false fact1509) (dec_false fact1510) (dec_false fact1511) (dec_false fact1512)
    (dec_false fact1513) (dec_true fact1514) (dec_false fact1515) (dec_false fact1516) (dec_false
    fact1517) (dec_false fact1518) (dec_false fact1519) (dec_false fact1520) (dec_false fact1521)
    (dec_false fact1522) (dec_false fact1523) (dec_false fact1524) (dec_false fact1525)

/-- Existence of the indicated topological profile. -/
theorem existsRow229 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269313
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℝ)), inferInstance, realises229⟩
-- 100000010011100000100000000000: product(integer-broom, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness236 : (T0Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (PreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℝ))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℝ)))) ∧ (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℝ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)))) := ⟨fact1526, fact1527, fact1528,
    fact1529, fact1530, fact1531, fact1532, fact1534, fact1535, fact1536, fact1537, fact1538,
    fact1539, fact1540, fact1541, fact1542, fact1543, fact1544, fact1545, fact1546, fact1547,
    fact1548, fact1549, fact1550, fact1551, fact1552, fact1553, fact1554, fact1555, fact1556⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises236 : Core.studyRow ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)) =
    (fun i ↦ (269441 : Nat).testBit i.val) :=
  Core.mk_realises 269441 (dec_true fact1526) (dec_false fact1527) (dec_false fact1528) (dec_false
    fact1529) (dec_false fact1530) (dec_false fact1531) (dec_false fact1532) (dec_true fact1534)
    (dec_false fact1535) (dec_false fact1536) (dec_true fact1537) (dec_true fact1538) (dec_true
    fact1539) (dec_false fact1540) (dec_false fact1541) (dec_false fact1542) (dec_false fact1543)
    (dec_false fact1544) (dec_true fact1545) (dec_false fact1546) (dec_false fact1547) (dec_false
    fact1548) (dec_false fact1549) (dec_false fact1550) (dec_false fact1551) (dec_false fact1552)
    (dec_false fact1553) (dec_false fact1554) (dec_false fact1555) (dec_false fact1556)

/-- Existence of the indicated topological profile. -/
theorem existsRow236 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269441
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℝ)), inferInstance, realises236⟩
-- 100000000010010000100000000000: product(kirch-space, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness240 : (T0Space ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (PreconnectedSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℝ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℝ)))) ∧ (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ))))
    ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)))) := ⟨fact1557, fact1558, fact1559,
    fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567, fact1568,
    fact1569, fact1570, fact1571, fact1572, fact1573, fact1574, fact1575, fact1576, fact1577,
    fact1578, fact1579, fact1580, fact1581, fact1582, fact1583, fact1584, fact1585, fact1586⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises240 : Core.studyRow ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)) =
    (fun i ↦ (271361 : Nat).testBit i.val) :=
  Core.mk_realises 271361 (dec_true fact1557) (dec_false fact1558) (dec_false fact1559) (dec_false
    fact1560) (dec_false fact1561) (dec_false fact1562) (dec_false fact1563) (dec_false fact1564)
    (dec_false fact1565) (dec_false fact1566) (dec_true fact1567) (dec_false fact1568) (dec_false
    fact1569) (dec_true fact1570) (dec_false fact1571) (dec_false fact1572) (dec_false fact1573)
    (dec_false fact1574) (dec_true fact1575) (dec_false fact1576) (dec_false fact1577) (dec_false
    fact1578) (dec_false fact1579) (dec_false fact1580) (dec_false fact1581) (dec_false fact1582)
    (dec_false fact1583) (dec_false fact1584) (dec_false fact1585) (dec_false fact1586)

/-- Existence of the indicated topological profile. -/
theorem existsRow240 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271361
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) × (Topology.WithUpper ℝ)), inferInstance, realises240⟩
-- 100000011011010000100000000000: reverse-nat-extension-bernstein

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness253 : (T0Space TopologyByExample.ReverseNatExtensionBernstein) ∧ (¬(T1Space
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(T2Space
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(T25Space
    TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(RegularSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (NormalSpace
    TopologyByExample.ReverseNatExtensionBernstein) ∧ (CompletelyNormalSpace
    TopologyByExample.ReverseNatExtensionBernstein) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (PreconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (LocallyConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.ReverseNatExtensionBernstein))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.ReverseNatExtensionBernstein) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(DiscreteTopology
    TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ReverseNatExtensionBernstein)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.ReverseNatExtensionBernstein))
    ∧ (¬(CompactSpace TopologyByExample.ReverseNatExtensionBernstein)) ∧ (¬(ParacompactSpace
    TopologyByExample.ReverseNatExtensionBernstein)) := ⟨fact1587, fact1593, fact1596, fact1597,
    fact1601, fact1605, fact1606, fact1608, fact1607, fact1609, fact1610, fact1594, fact1595,
    fact1611, fact1602, fact1612, fact1599, fact1613, fact1598, fact1614, fact1617, fact1618,
    fact1619, fact1615, fact1616, fact1620, fact1621, fact1590, fact1622, fact1623⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises253 : Core.studyRow (TopologyByExample.ReverseNatExtensionBernstein) = (fun i ↦
    (273793 : Nat).testBit i.val) :=
  Core.mk_realises 273793 (dec_true fact1587) (dec_false fact1593) (dec_false fact1596) (dec_false
    fact1597) (dec_false fact1601) (dec_false fact1605) (dec_false fact1606) (dec_true fact1608)
    (dec_true fact1607) (dec_false fact1609) (dec_true fact1610) (dec_true fact1594) (dec_false
    fact1595) (dec_true fact1611) (dec_false fact1602) (dec_false fact1612) (dec_false fact1599)
    (dec_false fact1613) (dec_true fact1598) (dec_false fact1614) (dec_false fact1617) (dec_false
    fact1618) (dec_false fact1619) (dec_false fact1615) (dec_false fact1616) (dec_false fact1620)
    (dec_false fact1621) (dec_false fact1590) (dec_false fact1622) (dec_false fact1623)

/-- Existence of the indicated topological profile. -/
theorem existsRow253 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273793
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ReverseNatExtensionBernstein), inferInstance, realises253⟩
-- 100000011011011000100000000000: closed-extension(right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness272 : (T0Space (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℝ))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℝ))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)))) := ⟨fact1624, fact1625, fact1626,
    fact1627, fact1628, fact1629, fact1630, fact1632, fact1634, fact1635, fact1637, fact1636,
    fact1638, fact1640, fact1639, fact1641, fact1643, fact1644, fact1646, fact1647, fact1648,
    fact1649, fact1650, fact1651, fact1652, fact1653, fact1654, fact1656, fact1657, fact1659⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises272 : Core.studyRow (TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)) =
    (fun i ↦ (290177 : Nat).testBit i.val) :=
  Core.mk_realises 290177 (dec_true fact1624) (dec_false fact1625) (dec_false fact1626) (dec_false
    fact1627) (dec_false fact1628) (dec_false fact1629) (dec_false fact1630) (dec_true fact1632)
    (dec_true fact1634) (dec_false fact1635) (dec_true fact1637) (dec_true fact1636) (dec_false
    fact1638) (dec_true fact1640) (dec_true fact1639) (dec_false fact1641) (dec_false fact1643)
    (dec_false fact1644) (dec_true fact1646) (dec_false fact1647) (dec_false fact1648) (dec_false
    fact1649) (dec_false fact1650) (dec_false fact1651) (dec_false fact1652) (dec_false fact1653)
    (dec_false fact1654) (dec_false fact1656) (dec_false fact1657) (dec_false fact1659)

/-- Existence of the indicated topological profile. -/
theorem existsRow272 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (290177
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (Topology.WithUpper ℝ)), inferInstance, realises272⟩
-- 100000011011111100100000000000: right-order-reals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness294 : (T0Space (Topology.WithUpper ℝ)) ∧ (¬(T1Space (Topology.WithUpper ℝ))) ∧
    (¬(T2Space (Topology.WithUpper ℝ))) ∧ (¬(T25Space (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper ℝ))) ∧ (¬(RegularSpace
    (Topology.WithUpper ℝ))) ∧ (¬(CompletelyRegularSpace (Topology.WithUpper ℝ))) ∧ (NormalSpace
    (Topology.WithUpper ℝ)) ∧ (CompletelyNormalSpace (Topology.WithUpper ℝ)) ∧
    (¬(PerfectlyNormalSpace (Topology.WithUpper ℝ))) ∧ (PreconnectedSpace (Topology.WithUpper ℝ)) ∧
    (TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℝ)) ∧
    (TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℝ)) ∧ (LocallyConnectedSpace
    (Topology.WithUpper ℝ)) ∧ (LocallyPathConnectedSpace (Topology.WithUpper ℝ)) ∧
    (TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℝ)) ∧
    (¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℝ)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper ℝ))) ∧
    (¬(TotallyDisconnectedSpace (Topology.WithUpper ℝ))) ∧ (¬(TotallySeparatedSpace
    (Topology.WithUpper ℝ))) ∧ (¬(ZeroDimensionalSpace (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.ScatteredSpace (Topology.WithUpper ℝ))) ∧ (¬(DiscreteTopology
    (Topology.WithUpper ℝ))) ∧ (¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℝ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℝ))) ∧ (¬(CompactSpace
    (Topology.WithUpper ℝ))) ∧ (¬(ParacompactSpace (Topology.WithUpper ℝ))) := ⟨Shared01.fact957,
    Shared01.fact958, fact75, fact77, fact79, fact83, fact85, Shared01.fact953, Shared01.fact941,
    fact106, Shared01.fact943, Shared01.fact942, Shared01.fact936, Shared01.fact952,
    Shared01.fact951, Shared01.fact950, fact1642, fact1660, Shared01.fact955, Shared01.fact959,
    fact102, fact104, fact107, fact110, Shared01.fact946, fact799, fact803, Shared01.fact944,
    Shared01.fact938, Shared01.fact954⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises294 : Core.studyRow (Topology.WithUpper ℝ) = (fun i ↦ (327041 : Nat).testBit
    i.val) :=
  Core.mk_realises 327041 (dec_true Shared01.fact957) (dec_false Shared01.fact958) (dec_false
    fact75) (dec_false fact77) (dec_false fact79) (dec_false fact83) (dec_false fact85) (dec_true
    Shared01.fact953) (dec_true Shared01.fact941) (dec_false fact106) (dec_true Shared01.fact943)
    (dec_true Shared01.fact942) (dec_true Shared01.fact936) (dec_true Shared01.fact952) (dec_true
    Shared01.fact951) (dec_true Shared01.fact950) (dec_false fact1642) (dec_false fact1660)
    (dec_true Shared01.fact955) (dec_false Shared01.fact959) (dec_false fact102) (dec_false
    fact104) (dec_false fact107) (dec_false fact110) (dec_false Shared01.fact946) (dec_false
    fact799) (dec_false fact803) (dec_false Shared01.fact944) (dec_false Shared01.fact938)
    (dec_false Shared01.fact954)

/-- Existence of the indicated topological profile. -/
theorem existsRow294 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (327041
    : Nat).testBit i.val) :=
  ⟨(Topology.WithUpper ℝ), inferInstance, realises294⟩
-- 111100000000000000010000000000: product(roy-lattice-space, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness299 : (T0Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(RegularSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompactSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)))) := ⟨fact1661,
    fact1662, fact1663, fact1664, fact1666, fact1667, fact1668, fact1669, fact1670, fact1671,
    fact1672, fact1673, fact1674, fact1675, fact1676, fact1677, fact1678, fact1679, fact1680,
    fact1681, fact1682, fact1683, fact1684, fact1685, fact1686, fact1687, fact1688, fact1689,
    fact1691, fact1692⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises299 : Core.studyRow ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (524303 : Nat).testBit i.val) :=
  Core.mk_realises 524303 (dec_true fact1661) (dec_true fact1662) (dec_true fact1663) (dec_true
    fact1664) (dec_false fact1666) (dec_false fact1667) (dec_false fact1668) (dec_false fact1669)
    (dec_false fact1670) (dec_false fact1671) (dec_false fact1672) (dec_false fact1673) (dec_false
    fact1674) (dec_false fact1675) (dec_false fact1676) (dec_false fact1677) (dec_false fact1678)
    (dec_false fact1679) (dec_false fact1680) (dec_true fact1681) (dec_false fact1682) (dec_false
    fact1683) (dec_false fact1684) (dec_false fact1685) (dec_false fact1686) (dec_false fact1687)
    (dec_false fact1688) (dec_false fact1689) (dec_false fact1691) (dec_false fact1692)

/-- Existence of the indicated topological profile. -/
theorem existsRow299 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524303
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises299⟩
-- 111110000010000011010000000000: wedge(knaster-rudin-bouquet, refined-erdos-infinity)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness345 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterRudinBouquet) (TopologyByExample.RefinedErdosInfinity))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterRudinBouquet) (TopologyByExample.RefinedErdosInfinity))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)))) := ⟨fact1705, fact1706, fact1707, fact1708,
    fact1709, fact1712, fact1714, fact1717, fact1718, fact1719, fact1721, fact1722, fact1723,
    fact1724, fact1725, fact1726, fact1728, fact1727, fact1729, fact1731, fact1732, fact1733,
    fact1734, fact1735, fact1736, fact1737, fact1738, fact1739, fact1740, fact1741⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises345 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterRudinBouquet) (TopologyByExample.RefinedErdosInfinity)) = (fun i ↦
    (721951 : Nat).testBit i.val) :=
  Core.mk_realises 721951 (dec_true fact1705) (dec_true fact1706) (dec_true fact1707) (dec_true
    fact1708) (dec_true fact1709) (dec_false fact1712) (dec_false fact1714) (dec_false fact1717)
    (dec_false fact1718) (dec_false fact1719) (dec_true fact1721) (dec_false fact1722) (dec_false
    fact1723) (dec_false fact1724) (dec_false fact1725) (dec_false fact1726) (dec_true fact1728)
    (dec_true fact1727) (dec_false fact1729) (dec_true fact1731) (dec_false fact1732) (dec_false
    fact1733) (dec_false fact1734) (dec_false fact1735) (dec_false fact1736) (dec_false fact1737)
    (dec_false fact1738) (dec_false fact1739) (dec_false fact1740) (dec_false fact1741)

/-- Existence of the indicated topological profile. -/
theorem existsRow345 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721951
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterRudinBouquet)
    (TopologyByExample.RefinedErdosInfinity)), inferInstance, realises345⟩
-- 111100000010000000110000000000: wedge(hewitt-tpd-rudin-bernstein, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness353 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)))) :=
    ⟨fact1742, fact1743, fact1744, fact1745, fact1746, fact1747, fact1748, fact1749, fact1750,
    fact1751, fact1752, fact1753, fact1754, fact1755, fact1756, fact1757, fact1758, fact1759,
    fact1760, fact1761, fact1762, fact1763, fact1764, fact1765, fact1766, fact1767, fact1768,
    fact1769, fact1770, fact1771⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises353 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.RoyLattice.Space)) = (fun
    i ↦ (787471 : Nat).testBit i.val) :=
  Core.mk_realises 787471 (dec_true fact1742) (dec_true fact1743) (dec_true fact1744) (dec_true
    fact1745) (dec_false fact1746) (dec_false fact1747) (dec_false fact1748) (dec_false fact1749)
    (dec_false fact1750) (dec_false fact1751) (dec_true fact1752) (dec_false fact1753) (dec_false
    fact1754) (dec_false fact1755) (dec_false fact1756) (dec_false fact1757) (dec_false fact1758)
    (dec_false fact1759) (dec_true fact1760) (dec_true fact1761) (dec_false fact1762) (dec_false
    fact1763) (dec_false fact1764) (dec_false fact1765) (dec_false fact1766) (dec_false fact1767)
    (dec_false fact1768) (dec_false fact1769) (dec_false fact1770) (dec_false fact1771)

/-- Existence of the indicated topological profile. -/
theorem existsRow353 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (787471
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises353⟩
-- 100000011000000000000001000000: sum(omega-one, right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness390 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(T1Space ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ))) ∧ (CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne)
    ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact1772, fact1774, fact1776, fact1778, fact1780, fact1781,
    fact1782, fact1783, fact1784, fact1785, fact1786, fact1787, fact1788, fact1789, fact1790,
    fact1791, fact1792, fact1793, fact1794, fact1796, fact1798, fact1800, fact1801, fact1802,
    fact1803, fact1804, fact1805, fact1806, fact1807, fact1808⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises390 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)) =
    (fun i ↦ (8388993 : Nat).testBit i.val) :=
  Core.mk_realises 8388993 (dec_true fact1772) (dec_false fact1774) (dec_false fact1776) (dec_false
    fact1778) (dec_false fact1780) (dec_false fact1781) (dec_false fact1782) (dec_true fact1783)
    (dec_true fact1784) (dec_false fact1785) (dec_false fact1786) (dec_false fact1787) (dec_false
    fact1788) (dec_false fact1789) (dec_false fact1790) (dec_false fact1791) (dec_false fact1792)
    (dec_false fact1793) (dec_false fact1794) (dec_false fact1796) (dec_false fact1798) (dec_false
    fact1800) (dec_false fact1801) (dec_true fact1802) (dec_false fact1803) (dec_false fact1804)
    (dec_false fact1805) (dec_false fact1806) (dec_false fact1807) (dec_false fact1808)

/-- Existence of the indicated topological profile. -/
theorem existsRow390 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8388993 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises390⟩
-- 100000000000010000000001000000: sum(khalimsky-omega-one, right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness393 : (T0Space ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))
    ∧ (¬(T1Space ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyOmegaOne)
    ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompactSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact1809, fact1810, fact1811, fact1812, fact1813, fact1814,
    fact1815, fact1816, fact1817, fact1818, fact1820, fact1821, fact1822, fact1823, fact1824,
    fact1825, fact1826, fact1827, fact1828, fact1829, fact1830, fact1831, fact1832, fact1833,
    fact1834, fact1835, fact1836, fact1837, fact1838, fact1839⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises393 : Core.studyRow ((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)) = (fun i ↦ (8396801 : Nat).testBit i.val) :=
  Core.mk_realises 8396801 (dec_true fact1809) (dec_false fact1810) (dec_false fact1811) (dec_false
    fact1812) (dec_false fact1813) (dec_false fact1814) (dec_false fact1815) (dec_false fact1816)
    (dec_false fact1817) (dec_false fact1818) (dec_false fact1820) (dec_false fact1821) (dec_false
    fact1822) (dec_true fact1823) (dec_false fact1824) (dec_false fact1825) (dec_false fact1826)
    (dec_false fact1827) (dec_false fact1828) (dec_false fact1829) (dec_false fact1830) (dec_false
    fact1831) (dec_false fact1832) (dec_true fact1833) (dec_false fact1834) (dec_false fact1835)
    (dec_false fact1836) (dec_false fact1837) (dec_false fact1838) (dec_false fact1839)

/-- Existence of the indicated topological profile. -/
theorem existsRow393 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8396801 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises393⟩
-- 100000010000011000000001000000: sum(poset-two-zeros, right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness396 : (T0Space ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(T1Space ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℕᵒᵈ))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℕᵒᵈ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact1840, fact1841,
    fact1842, fact1843, fact1844, fact1845, fact1846, fact1847, fact1848, fact1849, fact1850,
    fact1851, fact1852, fact1853, fact1854, fact1855, fact1856, fact1857, fact1858, fact1859,
    fact1860, fact1861, fact1862, fact1863, fact1864, fact1865, fact1866, fact1867, fact1868,
    fact1869⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises396 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ))
    = (fun i ↦ (8413313 : Nat).testBit i.val) :=
  Core.mk_realises 8413313 (dec_true fact1840) (dec_false fact1841) (dec_false fact1842) (dec_false
    fact1843) (dec_false fact1844) (dec_false fact1845) (dec_false fact1846) (dec_true fact1847)
    (dec_false fact1848) (dec_false fact1849) (dec_false fact1850) (dec_false fact1851) (dec_false
    fact1852) (dec_true fact1853) (dec_true fact1854) (dec_false fact1855) (dec_false fact1856)
    (dec_false fact1857) (dec_false fact1858) (dec_false fact1859) (dec_false fact1860) (dec_false
    fact1861) (dec_false fact1862) (dec_true fact1863) (dec_false fact1864) (dec_false fact1865)
    (dec_false fact1866) (dec_false fact1867) (dec_false fact1868) (dec_false fact1869)

/-- Existence of the indicated topological profile. -/
theorem existsRow396 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8413313 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises396⟩
-- 100000011000011000000001000000: sum(right-order-reverse-naturals, right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness397 : (T0Space ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(T1Space
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space ((Topology.WithUpper ℕᵒᵈ)
    ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (NormalSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧ (CompletelyNormalSpace
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(PerfectlyNormalSpace
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PreconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (LocallyConnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (LocallyPathConnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper
    ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper
    ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(DiscreteTopology ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℕᵒᵈ) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(ParacompactSpace ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact1870,
    fact1871, fact1872, fact1873, fact1874, fact1875, fact1876, fact1877, fact1878, fact1879,
    fact1880, fact1881, fact1882, fact1883, fact1884, fact1887, fact1888, fact1889, fact1890,
    fact1891, fact1892, fact1893, fact1894, fact1895, fact1896, fact1898, fact1900, fact1901,
    fact1902, fact1903⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises397 : Core.studyRow ((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)) = (fun i
    ↦ (8413569 : Nat).testBit i.val) :=
  Core.mk_realises 8413569 (dec_true fact1870) (dec_false fact1871) (dec_false fact1872) (dec_false
    fact1873) (dec_false fact1874) (dec_false fact1875) (dec_false fact1876) (dec_true fact1877)
    (dec_true fact1878) (dec_false fact1879) (dec_false fact1880) (dec_false fact1881) (dec_false
    fact1882) (dec_true fact1883) (dec_true fact1884) (dec_false fact1887) (dec_false fact1888)
    (dec_false fact1889) (dec_false fact1890) (dec_false fact1891) (dec_false fact1892) (dec_false
    fact1893) (dec_false fact1894) (dec_true fact1895) (dec_false fact1896) (dec_false fact1898)
    (dec_false fact1900) (dec_false fact1901) (dec_false fact1902) (dec_false fact1903)

/-- Existence of the indicated topological profile. -/
theorem existsRow397 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8413569 : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕᵒᵈ) ⊕ (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises397⟩
-- 100000000011000000100001000000: product(khalimsky-line, reverse-nat-extension-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness399 : (T0Space ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(T2Space ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (PreconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) := ⟨fact1906, fact1909, fact1910, fact1911,
    fact1912, fact1913, fact1914, fact1915, fact1916, fact1917, fact1921, fact1922, fact1926,
    fact1928, fact1930, fact1931, fact1934, fact1935, fact1937, fact1938, fact1939, fact1940,
    fact1941, fact1923, fact1924, fact1942, fact1943, fact1945, fact1946, fact1949⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises399 : Core.studyRow ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)) = (fun i ↦ (8653825 : Nat).testBit i.val) :=
  Core.mk_realises 8653825 (dec_true fact1906) (dec_false fact1909) (dec_false fact1910) (dec_false
    fact1911) (dec_false fact1912) (dec_false fact1913) (dec_false fact1914) (dec_false fact1915)
    (dec_false fact1916) (dec_false fact1917) (dec_true fact1921) (dec_true fact1922) (dec_false
    fact1926) (dec_false fact1928) (dec_false fact1930) (dec_false fact1931) (dec_false fact1934)
    (dec_false fact1935) (dec_true fact1937) (dec_false fact1938) (dec_false fact1939) (dec_false
    fact1940) (dec_false fact1941) (dec_true fact1923) (dec_false fact1924) (dec_false fact1942)
    (dec_false fact1943) (dec_false fact1945) (dec_false fact1946) (dec_false fact1949)

/-- Existence of the indicated topological profile. -/
theorem existsRow399 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8653825 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) × (TopologyByExample.ReverseNatExtensionOmegaOne)),
    inferInstance, realises399⟩
-- 100000010011000000100001000000: product(poset-two-zeros, reverse-nat-extension-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness400 : (T0Space ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(T1Space
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(T2Space ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (NormalSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (PreconnectedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(CompactSpace
    ((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) := ⟨fact1950, fact1951, fact1952, fact1953,
    fact1954, fact1955, fact1956, fact1958, fact1959, fact1960, fact1961, fact1962, fact1966,
    fact1967, fact1968, fact1969, fact1970, fact1971, fact1972, fact1973, fact1974, fact1975,
    fact1976, fact1963, fact1964, fact1977, fact1978, fact1979, fact1982, fact1983⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises400 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ×
    (TopologyByExample.ReverseNatExtensionOmegaOne)) = (fun i ↦ (8653953 : Nat).testBit i.val) :=
  Core.mk_realises 8653953 (dec_true fact1950) (dec_false fact1951) (dec_false fact1952) (dec_false
    fact1953) (dec_false fact1954) (dec_false fact1955) (dec_false fact1956) (dec_true fact1958)
    (dec_false fact1959) (dec_false fact1960) (dec_true fact1961) (dec_true fact1962) (dec_false
    fact1966) (dec_false fact1967) (dec_false fact1968) (dec_false fact1969) (dec_false fact1970)
    (dec_false fact1971) (dec_true fact1972) (dec_false fact1973) (dec_false fact1974) (dec_false
    fact1975) (dec_false fact1976) (dec_true fact1963) (dec_false fact1964) (dec_false fact1977)
    (dec_false fact1978) (dec_false fact1979) (dec_false fact1982) (dec_false fact1983)

/-- Existence of the indicated topological profile. -/
theorem existsRow400 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8653953 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) × (TopologyByExample.ReverseNatExtensionOmegaOne)),
    inferInstance, realises400⟩
-- 100000011011000000100001000000: reverse-nat-extension-omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness401 : (T0Space TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (¬(T1Space
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(T2Space
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(T25Space
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.ReverseNatExtensionOmegaOne))
    ∧ (¬(RegularSpace TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (NormalSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (CompletelyNormalSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (PreconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) ∧ (¬(DiscreteTopology
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.ReverseNatExtensionOmegaOne))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(CompactSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) ∧ (¬(ParacompactSpace
    TopologyByExample.ReverseNatExtensionOmegaOne)) := ⟨fact1905, fact1985, fact1987, fact1988,
    fact1989, fact1992, fact1993, fact1995, fact1994, fact1996, fact1920, fact1919, fact1986,
    fact1927, fact1929, fact1997, fact1932, fact1998, fact1936, fact1999, fact2000, fact2001,
    fact2002, fact1904, fact2003, fact2004, fact2005, fact1944, fact1981, fact1948⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises401 : Core.studyRow (TopologyByExample.ReverseNatExtensionOmegaOne) = (fun i ↦
    (8654209 : Nat).testBit i.val) :=
  Core.mk_realises 8654209 (dec_true fact1905) (dec_false fact1985) (dec_false fact1987) (dec_false
    fact1988) (dec_false fact1989) (dec_false fact1992) (dec_false fact1993) (dec_true fact1995)
    (dec_true fact1994) (dec_false fact1996) (dec_true fact1920) (dec_true fact1919) (dec_false
    fact1986) (dec_false fact1927) (dec_false fact1929) (dec_false fact1997) (dec_false fact1932)
    (dec_false fact1998) (dec_true fact1936) (dec_false fact1999) (dec_false fact2000) (dec_false
    fact2001) (dec_false fact2002) (dec_true fact1904) (dec_false fact2003) (dec_false fact2004)
    (dec_false fact2005) (dec_false fact1944) (dec_false fact1981) (dec_false fact1948)

/-- Existence of the indicated topological profile. -/
theorem existsRow401 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8654209 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ReverseNatExtensionOmegaOne), inferInstance, realises401⟩
-- 100000010011011000100001000000: closed-extension(reverse-nat-extension-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness406 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)))) := ⟨fact2006, fact2007, fact2008, fact2009,
    fact2010, fact2011, fact2012, fact2014, fact2018, fact2019, fact2021, fact2020, fact2022,
    fact2024, fact2023, fact2025, fact2026, fact2027, fact2028, fact2029, fact2030, fact2031,
    fact2032, fact2033, fact2034, fact2035, fact2036, fact2038, fact2039, fact2041⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises406 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.ReverseNatExtensionOmegaOne)) = (fun i ↦ (8678529 : Nat).testBit i.val) :=
  Core.mk_realises 8678529 (dec_true fact2006) (dec_false fact2007) (dec_false fact2008) (dec_false
    fact2009) (dec_false fact2010) (dec_false fact2011) (dec_false fact2012) (dec_true fact2014)
    (dec_false fact2018) (dec_false fact2019) (dec_true fact2021) (dec_true fact2020) (dec_false
    fact2022) (dec_true fact2024) (dec_true fact2023) (dec_false fact2025) (dec_false fact2026)
    (dec_false fact2027) (dec_true fact2028) (dec_false fact2029) (dec_false fact2030) (dec_false
    fact2031) (dec_false fact2032) (dec_true fact2033) (dec_false fact2034) (dec_false fact2035)
    (dec_false fact2036) (dec_false fact2038) (dec_false fact2039) (dec_false fact2041)

/-- Existence of the indicated topological profile. -/
theorem existsRow406 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8678529 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.ReverseNatExtensionOmegaOne)),
    inferInstance, realises406⟩
-- 100000011011011000100001000000: right-order-reverse-naturals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness407 : (T0Space (Topology.WithUpper ℕᵒᵈ)) ∧ (¬(T1Space (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(T2Space (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(T25Space (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(RegularSpace
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompletelyRegularSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (NormalSpace (Topology.WithUpper ℕᵒᵈ)) ∧ (CompletelyNormalSpace (Topology.WithUpper ℕᵒᵈ)) ∧
    (¬(PerfectlyNormalSpace (Topology.WithUpper ℕᵒᵈ))) ∧ (PreconnectedSpace (Topology.WithUpper
    ℕᵒᵈ)) ∧ (TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℕᵒᵈ)) ∧
    (¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℕᵒᵈ))) ∧ (LocallyConnectedSpace
    (Topology.WithUpper ℕᵒᵈ)) ∧ (LocallyPathConnectedSpace (Topology.WithUpper ℕᵒᵈ)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℕᵒᵈ))) ∧
    (TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℕᵒᵈ)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TotallyDisconnectedSpace (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TotallySeparatedSpace
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(ZeroDimensionalSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (TopologyByExample.ScatteredSpace (Topology.WithUpper ℕᵒᵈ)) ∧ (¬(DiscreteTopology
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompactSpace
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(ParacompactSpace (Topology.WithUpper ℕᵒᵈ))) :=
    ⟨Shared03.fact606, fact1773, fact1775, fact1777, fact1779, Shared03.fact609, Shared03.fact610,
    Shared03.fact639, Shared03.fact603, Shared03.fact645, Shared03.fact614, Shared03.fact613,
    fact1885, Shared03.fact629, Shared03.fact628, fact1886, fact2044, fact2042, Shared03.fact649,
    fact1795, fact1797, fact1799, Shared03.fact665, Shared01.fact983, Shared03.fact621, fact1897,
    fact1899, Shared03.fact617, Shared03.fact591, Shared03.fact642⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises407 : Core.studyRow (Topology.WithUpper ℕᵒᵈ) = (fun i ↦ (8678785 : Nat).testBit
    i.val) :=
  Core.mk_realises 8678785 (dec_true Shared03.fact606) (dec_false fact1773) (dec_false fact1775)
    (dec_false fact1777) (dec_false fact1779) (dec_false Shared03.fact609) (dec_false
    Shared03.fact610) (dec_true Shared03.fact639) (dec_true Shared03.fact603) (dec_false
    Shared03.fact645) (dec_true Shared03.fact614) (dec_true Shared03.fact613) (dec_false fact1885)
    (dec_true Shared03.fact629) (dec_true Shared03.fact628) (dec_false fact1886) (dec_false
    fact2044) (dec_false fact2042) (dec_true Shared03.fact649) (dec_false fact1795) (dec_false
    fact1797) (dec_false fact1799) (dec_false Shared03.fact665) (dec_true Shared01.fact983)
    (dec_false Shared03.fact621) (dec_false fact1897) (dec_false fact1899) (dec_false
    Shared03.fact617) (dec_false Shared03.fact591) (dec_false Shared03.fact642)

/-- Existence of the indicated topological profile. -/
theorem existsRow407 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8678785 : Nat).testBit i.val) :=
  ⟨(Topology.WithUpper ℕᵒᵈ), inferInstance, realises407⟩
-- 111100000000000000000000000100: sum(long-line, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness429 : (T0Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T25Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.LongLine)
    ⊕ (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)))) := ⟨fact2045, fact2046, fact2047, fact2048, fact2049,
    fact2050, fact2051, fact2052, fact2053, fact2054, fact2056, fact2057, fact2058, fact2059,
    fact2060, fact2061, fact2062, fact2064, fact2065, fact2063, fact2066, fact2067, fact2068,
    fact2069, fact2070, fact2071, fact2072, fact2073, fact2074, fact2075⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises429 : Core.studyRow ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (134217743 : Nat).testBit i.val) :=
  Core.mk_realises 134217743 (dec_true fact2045) (dec_true fact2046) (dec_true fact2047) (dec_true
    fact2048) (dec_false fact2049) (dec_false fact2050) (dec_false fact2051) (dec_false fact2052)
    (dec_false fact2053) (dec_false fact2054) (dec_false fact2056) (dec_false fact2057) (dec_false
    fact2058) (dec_false fact2059) (dec_false fact2060) (dec_false fact2061) (dec_false fact2062)
    (dec_false fact2064) (dec_false fact2065) (dec_false fact2063) (dec_false fact2066) (dec_false
    fact2067) (dec_false fact2068) (dec_false fact2069) (dec_false fact2070) (dec_false fact2071)
    (dec_false fact2072) (dec_true fact2073) (dec_false fact2074) (dec_false fact2075)

/-- Existence of the indicated topological profile. -/
theorem existsRow429 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217743 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLine) ⊕ (TopologyByExample.RoyLattice.Space)), inferInstance,
    realises429⟩
-- 111100000010000000000000000100: wedge(unit-interval, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness450 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RoyLattice.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)))) :=
    ⟨fact2076, fact2077, fact2078, fact2079, fact2080, fact2081, fact2082, fact2083, fact2084,
    fact2085, fact2086, fact2087, fact2088, fact2089, fact2090, fact2091, fact2092, fact2093,
    fact2094, fact2095, fact2096, fact2097, fact2098, fact2099, fact2100, fact2101, fact2102,
    fact2103, fact2104, fact2105⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises450 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (134218767 : Nat).testBit i.val) :=
  Core.mk_realises 134218767 (dec_true fact2076) (dec_true fact2077) (dec_true fact2078) (dec_true
    fact2079) (dec_false fact2080) (dec_false fact2081) (dec_false fact2082) (dec_false fact2083)
    (dec_false fact2084) (dec_false fact2085) (dec_true fact2086) (dec_false fact2087) (dec_false
    fact2088) (dec_false fact2089) (dec_false fact2090) (dec_false fact2091) (dec_false fact2092)
    (dec_false fact2093) (dec_false fact2094) (dec_false fact2095) (dec_false fact2096) (dec_false
    fact2097) (dec_false fact2098) (dec_false fact2099) (dec_false fact2100) (dec_false fact2101)
    (dec_false fact2102) (dec_true fact2103) (dec_false fact2104) (dec_false fact2105)

/-- Existence of the indicated topological profile. -/
theorem existsRow450 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218767 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RoyLattice.Space)),
    inferInstance, realises450⟩
-- 000000011011000000000000000100: wedge( indiscrete-loop-blowup( wedge( closed-extension(
--   right-order-naturals), long-line)), warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness475 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)))) := ⟨fact2108, fact2110,
    fact2118, fact2120, fact2122, fact2123, fact2127, fact2129, fact2131, fact2135, fact2137,
    fact2139, fact2141, fact2142, fact2143, fact2145, fact2148, fact2151, fact2147, fact2153,
    fact2155, fact2157, fact2159, fact2161, fact2163, fact2165, fact2167, fact2173, fact2176,
    fact2179⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises475 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (134221184 : Nat).testBit i.val) :=
  Core.mk_realises 134221184 (dec_false fact2108) (dec_false fact2110) (dec_false fact2118)
    (dec_false fact2120) (dec_false fact2122) (dec_false fact2123) (dec_false fact2127) (dec_true
    fact2129) (dec_true fact2131) (dec_false fact2135) (dec_true fact2137) (dec_true fact2139)
    (dec_false fact2141) (dec_false fact2142) (dec_false fact2143) (dec_false fact2145) (dec_false
    fact2148) (dec_false fact2151) (dec_false fact2147) (dec_false fact2153) (dec_false fact2155)
    (dec_false fact2157) (dec_false fact2159) (dec_false fact2161) (dec_false fact2163) (dec_false
    fact2165) (dec_false fact2167) (dec_true fact2173) (dec_false fact2176) (dec_false fact2179)

/-- Existence of the indicated topological profile. -/
theorem existsRow475 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134221184 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) (TopologyByExample.WarsawCircle)), inferInstance, realises475⟩
-- 111100000011100000000000000100: uniform-cone(roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness483 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)))) := ⟨fact2180, fact2181,
    fact2182, fact2183, fact2184, fact2185, fact2186, fact2187, fact2188, fact2189, fact2191,
    fact2190, fact2192, fact2193, fact2194, fact2195, fact2196, fact2197, fact2198, fact2200,
    fact2203, fact2204, fact2205, fact2206, fact2202, fact2201, fact2207, fact2208, fact2209,
    fact2210⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises483 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (134224911 : Nat).testBit i.val) :=
  Core.mk_realises 134224911 (dec_true fact2180) (dec_true fact2181) (dec_true fact2182) (dec_true
    fact2183) (dec_false fact2184) (dec_false fact2185) (dec_false fact2186) (dec_false fact2187)
    (dec_false fact2188) (dec_false fact2189) (dec_true fact2191) (dec_true fact2190) (dec_true
    fact2192) (dec_false fact2193) (dec_false fact2194) (dec_false fact2195) (dec_false fact2196)
    (dec_false fact2197) (dec_false fact2198) (dec_false fact2200) (dec_false fact2203) (dec_false
    fact2204) (dec_false fact2205) (dec_false fact2206) (dec_false fact2202) (dec_false fact2201)
    (dec_false fact2207) (dec_true fact2208) (dec_false fact2209) (dec_false fact2210)

/-- Existence of the indicated topological profile. -/
theorem existsRow483 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224911 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.RoyLattice.Space)), inferInstance, realises483⟩
-- 111100000010000000100000000100: wedge(hewitt-condensed-comb, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness663 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)))) := ⟨fact2211, fact2212, fact2213, fact2214, fact2215,
    fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223, fact2224,
    fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2231, fact2232, fact2233,
    fact2234, fact2235, fact2236, fact2237, fact2238, fact2239, fact2240⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises663 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.RoyLattice.Space)) = (fun i ↦
    (134480911 : Nat).testBit i.val) :=
  Core.mk_realises 134480911 (dec_true fact2211) (dec_true fact2212) (dec_true fact2213) (dec_true
    fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217) (dec_false fact2218)
    (dec_false fact2219) (dec_false fact2220) (dec_true fact2221) (dec_false fact2222) (dec_false
    fact2223) (dec_false fact2224) (dec_false fact2225) (dec_false fact2226) (dec_false fact2227)
    (dec_false fact2228) (dec_true fact2229) (dec_false fact2230) (dec_false fact2231) (dec_false
    fact2232) (dec_false fact2233) (dec_false fact2234) (dec_false fact2235) (dec_false fact2236)
    (dec_false fact2237) (dec_true fact2238) (dec_false fact2239) (dec_false fact2240)

/-- Existence of the indicated topological profile. -/
theorem existsRow663 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480911 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises663⟩
-- 100000000010000011100000000100: wedge(sierpinski-space, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness741 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)))) :=
    ⟨fact2241, fact2242, fact2243, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249,
    fact2250, fact2251, fact2252, fact2253, fact2254, fact2255, fact2256, fact2258, fact2257,
    fact2259, fact2260, fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267,
    fact2268, fact2269, fact2270⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises741 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (134677505 : Nat).testBit i.val) :=
  Core.mk_realises 134677505 (dec_true fact2241) (dec_false fact2242) (dec_false fact2243)
    (dec_false fact2244) (dec_false fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false
    fact2248) (dec_false fact2249) (dec_false fact2250) (dec_true fact2251) (dec_false fact2252)
    (dec_false fact2253) (dec_false fact2254) (dec_false fact2255) (dec_false fact2256) (dec_true
    fact2258) (dec_true fact2257) (dec_true fact2259) (dec_false fact2260) (dec_false fact2261)
    (dec_false fact2262) (dec_false fact2263) (dec_false fact2264) (dec_false fact2265) (dec_false
    fact2266) (dec_false fact2267) (dec_true fact2268) (dec_false fact2269) (dec_false fact2270)

/-- Existence of the indicated topological profile. -/
theorem existsRow741 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134677505 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.RoyLattice.Space)), inferInstance,
    realises741⟩
-- 110000000010000011010000000100: wedge(opc-rationals, refined-erdos-infinity)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness793 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)))) := ⟨fact2271, fact2272, fact2273, fact2274,
    fact2275, fact2276, fact2277, fact2278, fact2279, fact2280, fact2281, fact2282, fact2283,
    fact2284, fact2285, fact2286, fact2288, fact2287, fact2291, fact2292, fact2293, fact2294,
    fact2295, fact2296, fact2297, fact2298, fact2299, fact2302, fact2303, fact2305⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises793 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.RefinedErdosInfinity)) = (fun i ↦ (134939651 : Nat).testBit i.val) :=
  Core.mk_realises 134939651 (dec_true fact2271) (dec_true fact2272) (dec_false fact2273)
    (dec_false fact2274) (dec_false fact2275) (dec_false fact2276) (dec_false fact2277) (dec_false
    fact2278) (dec_false fact2279) (dec_false fact2280) (dec_true fact2281) (dec_false fact2282)
    (dec_false fact2283) (dec_false fact2284) (dec_false fact2285) (dec_false fact2286) (dec_true
    fact2288) (dec_true fact2287) (dec_false fact2291) (dec_true fact2292) (dec_false fact2293)
    (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false fact2297) (dec_false
    fact2298) (dec_false fact2299) (dec_true fact2302) (dec_false fact2303) (dec_false fact2305)

/-- Existence of the indicated topological profile. -/
theorem existsRow793 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939651 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.RefinedErdosInfinity)),
    inferInstance, realises793⟩
-- 111100000010000011010000000100: wedge(knaster-kuratowski-fan, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness795 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)))) := ⟨fact2306,
    fact2307, fact2308, fact2309, fact2310, fact2311, fact2312, fact2313, fact2314, fact2315,
    fact2316, fact2317, fact2318, fact2319, fact2320, fact2321, fact2323, fact2322, fact2324,
    fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332, fact2333,
    fact2334, fact2335⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises795 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RoyLattice.Space)) = (fun i ↦
    (134939663 : Nat).testBit i.val) :=
  Core.mk_realises 134939663 (dec_true fact2306) (dec_true fact2307) (dec_true fact2308) (dec_true
    fact2309) (dec_false fact2310) (dec_false fact2311) (dec_false fact2312) (dec_false fact2313)
    (dec_false fact2314) (dec_false fact2315) (dec_true fact2316) (dec_false fact2317) (dec_false
    fact2318) (dec_false fact2319) (dec_false fact2320) (dec_false fact2321) (dec_true fact2323)
    (dec_true fact2322) (dec_false fact2324) (dec_true fact2325) (dec_false fact2326) (dec_false
    fact2327) (dec_false fact2328) (dec_false fact2329) (dec_false fact2330) (dec_false fact2331)
    (dec_false fact2332) (dec_true fact2333) (dec_false fact2334) (dec_false fact2335)

/-- Existence of the indicated topological profile. -/
theorem existsRow795 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939663 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises795⟩
-- 111110000010000011010000000100: refined-erdos-infinity

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness796 : (T0Space TopologyByExample.RefinedErdosInfinity) ∧ (T1Space
    TopologyByExample.RefinedErdosInfinity) ∧ (T2Space TopologyByExample.RefinedErdosInfinity) ∧
    (T25Space TopologyByExample.RefinedErdosInfinity) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RefinedErdosInfinity) ∧
    (¬(RegularSpace TopologyByExample.RefinedErdosInfinity)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(NormalSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (PreconnectedSpace
    TopologyByExample.RefinedErdosInfinity) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.RefinedErdosInfinity) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.RefinedErdosInfinity) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RefinedErdosInfinity) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(DiscreteTopology
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RefinedErdosInfinity) ∧ (¬(CompactSpace
    TopologyByExample.RefinedErdosInfinity)) ∧ (¬(ParacompactSpace
    TopologyByExample.RefinedErdosInfinity)) := ⟨fact1704, fact1696, fact1695, fact1694, fact1693,
    fact1711, fact1713, fact1716, fact2336, fact2337, fact1720, fact2338, fact2339, fact2340,
    fact2341, fact2345, fact1700, fact1699, fact2290, fact1730, fact2346, fact2347, fact2348,
    fact2343, fact2344, fact2349, fact2350, fact2301, fact1702, fact2304⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises796 : Core.studyRow (TopologyByExample.RefinedErdosInfinity) = (fun i ↦ (134939679
    : Nat).testBit i.val) :=
  Core.mk_realises 134939679 (dec_true fact1704) (dec_true fact1696) (dec_true fact1695) (dec_true
    fact1694) (dec_true fact1693) (dec_false fact1711) (dec_false fact1713) (dec_false fact1716)
    (dec_false fact2336) (dec_false fact2337) (dec_true fact1720) (dec_false fact2338) (dec_false
    fact2339) (dec_false fact2340) (dec_false fact2341) (dec_false fact2345) (dec_true fact1700)
    (dec_true fact1699) (dec_false fact2290) (dec_true fact1730) (dec_false fact2346) (dec_false
    fact2347) (dec_false fact2348) (dec_false fact2343) (dec_false fact2344) (dec_false fact2349)
    (dec_false fact2350) (dec_true fact2301) (dec_false fact1702) (dec_false fact2304)

/-- Existence of the indicated topological profile. -/
theorem existsRow796 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939679 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RefinedErdosInfinity), inferInstance, realises796⟩
-- 111000000010000000110000000100: wedge(kirch-space, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness804 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)))) := ⟨fact2351, fact2352, fact2353, fact2354, fact2355,
    fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363, fact2364,
    fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371, fact2372, fact2373,
    fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2380⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises804 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (135005191 :
    Nat).testBit i.val) :=
  Core.mk_realises 135005191 (dec_true fact2351) (dec_true fact2352) (dec_true fact2353) (dec_false
    fact2354) (dec_false fact2355) (dec_false fact2356) (dec_false fact2357) (dec_false fact2358)
    (dec_false fact2359) (dec_false fact2360) (dec_true fact2361) (dec_false fact2362) (dec_false
    fact2363) (dec_false fact2364) (dec_false fact2365) (dec_false fact2366) (dec_false fact2367)
    (dec_false fact2368) (dec_true fact2369) (dec_true fact2370) (dec_false fact2371) (dec_false
    fact2372) (dec_false fact2373) (dec_false fact2374) (dec_false fact2375) (dec_false fact2376)
    (dec_false fact2377) (dec_true fact2378) (dec_false fact2379) (dec_false fact2380)

/-- Existence of the indicated topological profile. -/
theorem existsRow804 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135005191 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises804⟩
-- 111100000010000000110000000100: product(roy-lattice-space, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness805 : (T0Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (T25Space ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(RegularSpace ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.RoyLattice.Space)
    × (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(CompactSpace ((TopologyByExample.RoyLattice.Space)
    × (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)))) := ⟨fact2381,
    fact2382, fact2383, fact2384, fact2385, fact2386, fact2387, fact2388, fact2389, fact2390,
    fact2391, fact2392, fact2393, fact2394, fact2395, fact2396, fact2397, fact2398, fact2399,
    fact2400, fact2401, fact2402, fact2403, fact2404, fact2405, fact2406, fact2407, fact2410,
    fact2411, fact2412⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises805 : Core.studyRow ((TopologyByExample.RoyLattice.Space) ×
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (135005199 : Nat).testBit i.val) :=
  Core.mk_realises 135005199 (dec_true fact2381) (dec_true fact2382) (dec_true fact2383) (dec_true
    fact2384) (dec_false fact2385) (dec_false fact2386) (dec_false fact2387) (dec_false fact2388)
    (dec_false fact2389) (dec_false fact2390) (dec_true fact2391) (dec_false fact2392) (dec_false
    fact2393) (dec_false fact2394) (dec_false fact2395) (dec_false fact2396) (dec_false fact2397)
    (dec_false fact2398) (dec_true fact2399) (dec_true fact2400) (dec_false fact2401) (dec_false
    fact2402) (dec_false fact2403) (dec_false fact2404) (dec_false fact2405) (dec_false fact2406)
    (dec_false fact2407) (dec_true fact2410) (dec_false fact2411) (dec_false fact2412)

/-- Existence of the indicated topological profile. -/
theorem existsRow805 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135005199 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RoyLattice.Space) × (TopologyByExample.RoyLattice.Space)), inferInstance,
    realises805⟩
-- 111100000010000011110000000100: roy-lattice-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness818 : (T0Space TopologyByExample.RoyLattice.Space) ∧ (T1Space
    TopologyByExample.RoyLattice.Space) ∧ (T2Space TopologyByExample.RoyLattice.Space) ∧ (T25Space
    TopologyByExample.RoyLattice.Space) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(RegularSpace TopologyByExample.RoyLattice.Space)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.RoyLattice.Space)) ∧ (¬(NormalSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RoyLattice.Space)) ∧ (PreconnectedSpace TopologyByExample.RoyLattice.Space) ∧
    (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.RoyLattice.Space)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.RoyLattice.Space)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.RoyLattice.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RoyLattice.Space)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.RoyLattice.Space) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.RoyLattice.Space) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RoyLattice.Space) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RoyLattice.Space) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RoyLattice.Space)) ∧ (¬(DiscreteTopology TopologyByExample.RoyLattice.Space))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.RoyLattice.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.RoyLattice.Space)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.RoyLattice.Space) ∧
    (¬(CompactSpace TopologyByExample.RoyLattice.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.RoyLattice.Space)) := ⟨Shared00.fact1012, Shared00.fact1011,
    Shared00.fact994, Shared00.fact993, Shared00.fact1007, Shared00.fact1000, Shared00.fact1001,
    Shared00.fact997, Shared00.fact998, Shared00.fact1010, Shared00.fact1002, fact131, fact130,
    fact15, fact17, fact19, Shared00.fact987, Shared00.fact986, Shared00.fact1006,
    Shared00.fact1014, Shared00.fact1013, Shared00.fact1015, Shared00.fact1016, Shared00.fact990,
    Shared00.fact1005, Shared00.fact1008, Shared00.fact991, Shared00.fact1004, fact1690,
    Shared00.fact1009⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises818 : Core.studyRow (TopologyByExample.RoyLattice.Space) = (fun i ↦ (135201807 :
    Nat).testBit i.val) :=
  Core.mk_realises 135201807 (dec_true Shared00.fact1012) (dec_true Shared00.fact1011) (dec_true
    Shared00.fact994) (dec_true Shared00.fact993) (dec_false Shared00.fact1007) (dec_false
    Shared00.fact1000) (dec_false Shared00.fact1001) (dec_false Shared00.fact997) (dec_false
    Shared00.fact998) (dec_false Shared00.fact1010) (dec_true Shared00.fact1002) (dec_false
    fact131) (dec_false fact130) (dec_false fact15) (dec_false fact17) (dec_false fact19) (dec_true
    Shared00.fact987) (dec_true Shared00.fact986) (dec_true Shared00.fact1006) (dec_true
    Shared00.fact1014) (dec_false Shared00.fact1013) (dec_false Shared00.fact1015) (dec_false
    Shared00.fact1016) (dec_false Shared00.fact990) (dec_false Shared00.fact1005) (dec_false
    Shared00.fact1008) (dec_false Shared00.fact991) (dec_true Shared00.fact1004) (dec_false
    fact1690) (dec_false Shared00.fact1009)

/-- Existence of the indicated topological profile. -/
theorem existsRow818 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135201807 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RoyLattice.Space), inferInstance, realises818⟩
-- 111111111000010000000000000101: sum(long-circle, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness941 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (ℝ))) ∧ (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (ℝ))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)))) ∧
    (ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ))) := ⟨fact2413, fact2414,
    fact2415, fact2416, fact2417, fact2418, fact2419, fact2420, fact2421, fact2422, fact2423,
    fact2424, fact2425, fact2426, fact2427, fact2428, fact2429, fact2431, fact2432, fact2430,
    fact2433, fact2434, fact2435, fact2436, fact2437, fact2438, fact2439, fact2440, fact2441,
    fact2442⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises941 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)) = (fun i ↦
    (671097343 : Nat).testBit i.val) :=
  Core.mk_realises 671097343 (dec_true fact2413) (dec_true fact2414) (dec_true fact2415) (dec_true
    fact2416) (dec_true fact2417) (dec_true fact2418) (dec_true fact2419) (dec_true fact2420)
    (dec_true fact2421) (dec_false fact2422) (dec_false fact2423) (dec_false fact2424) (dec_false
    fact2425) (dec_true fact2426) (dec_false fact2427) (dec_false fact2428) (dec_false fact2429)
    (dec_false fact2431) (dec_false fact2432) (dec_false fact2430) (dec_false fact2433) (dec_false
    fact2434) (dec_false fact2435) (dec_false fact2436) (dec_false fact2437) (dec_false fact2438)
    (dec_false fact2439) (dec_true fact2440) (dec_false fact2441) (dec_true fact2442)

/-- Existence of the indicated topological profile. -/
theorem existsRow941 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097343 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℝ)), inferInstance, realises941⟩
-- 000001110011010000000000000101: indiscrete-tail-blowup(product(long-circle, real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness962 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay)
    × (ℝ)))) ∧ (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) := ⟨fact2443, fact2444, fact2447, fact2448, fact2449,
    fact2450, fact2451, fact2452, fact2453, fact2454, fact2455, fact2445, fact2446, fact2456,
    fact2457, fact2458, fact2459, fact2460, fact2461, fact2462, fact2463, fact2464, fact2465,
    fact2466, fact2467, fact2468, fact2469, fact2470, fact2471, fact2472⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises962 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) = (fun i ↦ (671100128 : Nat).testBit i.val) :=
  Core.mk_realises 671100128 (dec_false fact2443) (dec_false fact2444) (dec_false fact2447)
    (dec_false fact2448) (dec_false fact2449) (dec_true fact2450) (dec_true fact2451) (dec_true
    fact2452) (dec_false fact2453) (dec_false fact2454) (dec_true fact2455) (dec_true fact2445)
    (dec_false fact2446) (dec_true fact2456) (dec_false fact2457) (dec_false fact2458) (dec_false
    fact2459) (dec_false fact2460) (dec_false fact2461) (dec_false fact2462) (dec_false fact2463)
    (dec_false fact2464) (dec_false fact2465) (dec_false fact2466) (dec_false fact2467) (dec_false
    fact2468) (dec_false fact2469) (dec_true fact2470) (dec_false fact2471) (dec_true fact2472)

/-- Existence of the indicated topological profile. -/
theorem existsRow962 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100128 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))),
    inferInstance, realises962⟩
-- 000001111011010000000000000101: wedge(real-line, indiscrete-tail-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness965 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) := ⟨fact2473, fact2474, fact2475, fact2476, fact2477,
    fact2478, fact2479, fact2480, fact2481, fact2482, fact2483, fact2484, fact2485, fact2486,
    fact2487, fact2488, fact2490, fact2491, fact2489, fact2492, fact2493, fact2494, fact2495,
    fact2496, fact2497, fact2498, fact2499, fact2500, fact2501, fact2502⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises965 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (671100384 : Nat).testBit i.val) :=
  Core.mk_realises 671100384 (dec_false fact2473) (dec_false fact2474) (dec_false fact2475)
    (dec_false fact2476) (dec_false fact2477) (dec_true fact2478) (dec_true fact2479) (dec_true
    fact2480) (dec_true fact2481) (dec_false fact2482) (dec_true fact2483) (dec_true fact2484)
    (dec_false fact2485) (dec_true fact2486) (dec_false fact2487) (dec_false fact2488) (dec_false
    fact2490) (dec_false fact2491) (dec_false fact2489) (dec_false fact2492) (dec_false fact2493)
    (dec_false fact2494) (dec_false fact2495) (dec_false fact2496) (dec_false fact2497) (dec_false
    fact2498) (dec_false fact2499) (dec_true fact2500) (dec_false fact2501) (dec_true fact2502)

/-- Existence of the indicated topological profile. -/
theorem existsRow965 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100384 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises965⟩
-- 111111110011110000000000000101: product(long-circle, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness973 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) ∧ (T1Space
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) ∧ (T2Space ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay)
    × (ℝ))) ∧ (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) ∧ (¬(CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) ∧ (TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay)
    × (ℝ))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))) := ⟨fact2503, fact2504,
    Shared01.fact891, fact2505, fact2506, Shared01.fact895, Shared01.fact883, Shared01.fact892,
    Shared01.fact882, Shared01.fact894, Shared01.fact884, Shared01.fact893, Shared01.fact878,
    Shared01.fact887, Shared01.fact888, fact2507, fact2508, fact2509, fact2510, fact2511, fact2512,
    fact2513, fact2514, fact2515, fact2516, fact2517, fact2518, Shared01.fact885, Shared01.fact880,
    Shared01.fact889⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises973 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)) = (fun i ↦
    (671104255 : Nat).testBit i.val) :=
  Core.mk_realises 671104255 (dec_true fact2503) (dec_true fact2504) (dec_true Shared01.fact891)
    (dec_true fact2505) (dec_true fact2506) (dec_true Shared01.fact895) (dec_true Shared01.fact883)
    (dec_true Shared01.fact892) (dec_false Shared01.fact882) (dec_false Shared01.fact894) (dec_true
    Shared01.fact884) (dec_true Shared01.fact893) (dec_true Shared01.fact878) (dec_true
    Shared01.fact887) (dec_false Shared01.fact888) (dec_false fact2507) (dec_false fact2508)
    (dec_false fact2509) (dec_false fact2510) (dec_false fact2511) (dec_false fact2512) (dec_false
    fact2513) (dec_false fact2514) (dec_false fact2515) (dec_false fact2516) (dec_false fact2517)
    (dec_false fact2518) (dec_true Shared01.fact885) (dec_false Shared01.fact880) (dec_true
    Shared01.fact889)

/-- Existence of the indicated topological profile. -/
theorem existsRow973 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104255 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) × (ℝ)), inferInstance, realises973⟩
-- 100000011011110000000000000101: wedge(real-line, open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness975 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2519, fact2520, fact2521, fact2522,
    fact2523, fact2524, fact2525, fact2526, fact2527, fact2528, fact2529, fact2530, fact2531,
    fact2532, fact2533, fact2534, fact2536, fact2537, fact2535, fact2538, fact2539, fact2540,
    fact2541, fact2542, fact2543, fact2544, fact2545, fact2546, fact2547, fact2548⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises975 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (671104385 : Nat).testBit i.val) :=
  Core.mk_realises 671104385 (dec_true fact2519) (dec_false fact2520) (dec_false fact2521)
    (dec_false fact2522) (dec_false fact2523) (dec_false fact2524) (dec_false fact2525) (dec_true
    fact2526) (dec_true fact2527) (dec_false fact2528) (dec_true fact2529) (dec_true fact2530)
    (dec_true fact2531) (dec_true fact2532) (dec_false fact2533) (dec_false fact2534) (dec_false
    fact2536) (dec_false fact2537) (dec_false fact2535) (dec_false fact2538) (dec_false fact2539)
    (dec_false fact2540) (dec_false fact2541) (dec_false fact2542) (dec_false fact2543) (dec_false
    fact2544) (dec_false fact2545) (dec_true fact2546) (dec_false fact2547) (dec_true fact2548)

/-- Existence of the indicated topological profile. -/
theorem existsRow975 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104385 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises975⟩
-- 000001111011110000000000000101: wedge(real-line, indiscrete-loop-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness976 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) := ⟨fact2549, fact2550, fact2551, fact2552, fact2553,
    fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560, fact2561, fact2562,
    fact2563, fact2564, fact2566, fact2567, fact2565, fact2568, fact2569, fact2570, fact2571,
    fact2572, fact2573, fact2574, fact2575, fact2576, fact2577, fact2578⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises976 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (671104480 : Nat).testBit i.val) :=
  Core.mk_realises 671104480 (dec_false fact2549) (dec_false fact2550) (dec_false fact2551)
    (dec_false fact2552) (dec_false fact2553) (dec_true fact2554) (dec_true fact2555) (dec_true
    fact2556) (dec_true fact2557) (dec_false fact2558) (dec_true fact2559) (dec_true fact2560)
    (dec_true fact2561) (dec_true fact2562) (dec_false fact2563) (dec_false fact2564) (dec_false
    fact2566) (dec_false fact2567) (dec_false fact2565) (dec_false fact2568) (dec_false fact2569)
    (dec_false fact2570) (dec_false fact2571) (dec_false fact2572) (dec_false fact2573) (dec_false
    fact2574) (dec_false fact2575) (dec_true fact2576) (dec_false fact2577) (dec_true fact2578)

/-- Existence of the indicated topological profile. -/
theorem existsRow976 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104480 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises976⟩
-- 111111111011110000000000000101: wedge(long-circle, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness977 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (ℝ))) ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (ℝ)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ))) := ⟨fact2579, fact2580, fact2581, fact2582, fact2583,
    fact2584, fact2585, fact2586, fact2587, fact2588, fact2589, fact2590, fact2591, fact2592,
    fact2593, fact2594, fact2595, fact2596, fact2597, fact2598, fact2599, fact2600, fact2601,
    fact2602, fact2603, fact2604, fact2605, fact2606, fact2607, fact2608⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises977 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (ℝ)) = (fun i ↦ (671104511 : Nat).testBit i.val) :=
  Core.mk_realises 671104511 (dec_true fact2579) (dec_true fact2580) (dec_true fact2581) (dec_true
    fact2582) (dec_true fact2583) (dec_true fact2584) (dec_true fact2585) (dec_true fact2586)
    (dec_true fact2587) (dec_false fact2588) (dec_true fact2589) (dec_true fact2590) (dec_true
    fact2591) (dec_true fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2595)
    (dec_false fact2596) (dec_false fact2597) (dec_false fact2598) (dec_false fact2599) (dec_false
    fact2600) (dec_false fact2601) (dec_false fact2602) (dec_false fact2603) (dec_false fact2604)
    (dec_false fact2605) (dec_true fact2606) (dec_false fact2607) (dec_true fact2608)

/-- Existence of the indicated topological profile. -/
theorem existsRow977 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104511 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (ℝ)),
    inferInstance, realises977⟩
-- 000000011011111000000000000101: wedge( real-line, indiscrete-loop-blowup(
--   right-order-unit-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1006 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) := ⟨fact2609,
    fact2610, fact2611, fact2612, fact2613, fact2614, fact2615, fact2616, fact2617, fact2618,
    fact2619, fact2620, fact2621, fact2622, fact2623, fact2624, fact2626, fact2627, fact2625,
    fact2628, fact2629, fact2630, fact2631, fact2632, fact2633, fact2634, fact2635, fact2640,
    fact2641, fact2644⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1006 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))) = (fun i ↦
    (671120768 : Nat).testBit i.val) :=
  Core.mk_realises 671120768 (dec_false fact2609) (dec_false fact2610) (dec_false fact2611)
    (dec_false fact2612) (dec_false fact2613) (dec_false fact2614) (dec_false fact2615) (dec_true
    fact2616) (dec_true fact2617) (dec_false fact2618) (dec_true fact2619) (dec_true fact2620)
    (dec_true fact2621) (dec_true fact2622) (dec_true fact2623) (dec_false fact2624) (dec_false
    fact2626) (dec_false fact2627) (dec_false fact2625) (dec_false fact2628) (dec_false fact2629)
    (dec_false fact2630) (dec_false fact2631) (dec_false fact2632) (dec_false fact2633) (dec_false
    fact2634) (dec_false fact2635) (dec_true fact2640) (dec_false fact2641) (dec_true fact2644)

/-- Existence of the indicated topological profile. -/
theorem existsRow1006 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120768 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))), inferInstance, realises1006⟩
-- 100000011000011100000000000101: sum(right-order-unit-interval, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1018 : (T0Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(T1Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(T2Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(T25Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(RegularSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(CompletelyRegularSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (NormalSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace ((Topology.WithUpper (Icc (0 : ℝ) 1))
    ⊕ (TopologyByExample.Butterfly))) ∧ (¬(PerfectlyNormalSpace ((Topology.WithUpper (Icc (0 : ℝ)
    1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper (Icc (0 : ℝ)
    1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (LocallyConnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1))
    ⊕ (TopologyByExample.Butterfly))) ∧ (LocallyPathConnectedSpace ((Topology.WithUpper (Icc (0 :
    ℝ) 1)) ⊕ (TopologyByExample.Butterfly))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper
    (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper (Icc (0 : ℝ)
    1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper (Icc (0 :
    ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly))) := ⟨fact2645, fact2646, fact2647, fact2648, fact2649, fact2650,
    fact2651, fact2652, fact2653, fact2654, fact2656, fact2657, fact2658, fact2659, fact2660,
    fact2661, fact2662, fact2663, fact2664, fact2665, fact2666, fact2667, fact2668, fact2669,
    fact2670, fact2671, fact2672, fact2673, fact2674, fact2675⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1018 : Core.studyRow ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (TopologyByExample.Butterfly)) = (fun i ↦ (671146369 : Nat).testBit i.val) :=
  Core.mk_realises 671146369 (dec_true fact2645) (dec_false fact2646) (dec_false fact2647)
    (dec_false fact2648) (dec_false fact2649) (dec_false fact2650) (dec_false fact2651) (dec_true
    fact2652) (dec_true fact2653) (dec_false fact2654) (dec_false fact2656) (dec_false fact2657)
    (dec_false fact2658) (dec_true fact2659) (dec_true fact2660) (dec_true fact2661) (dec_false
    fact2662) (dec_false fact2663) (dec_false fact2664) (dec_false fact2665) (dec_false fact2666)
    (dec_false fact2667) (dec_false fact2668) (dec_false fact2669) (dec_false fact2670) (dec_false
    fact2671) (dec_false fact2672) (dec_true fact2673) (dec_false fact2674) (dec_true fact2675)

/-- Existence of the indicated topological profile. -/
theorem existsRow1018 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146369 : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (TopologyByExample.Butterfly)), inferInstance,
    realises1018⟩
-- 111111111100011100000000011101: sum(real-line, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1153 : (T0Space ((ℝ) ⊕ (ℝ))) ∧ (T1Space ((ℝ) ⊕ (ℝ))) ∧ (T2Space ((ℝ) ⊕ (ℝ))) ∧
    (T25Space ((ℝ) ⊕ (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((ℝ) ⊕ (ℝ))) ∧
    (RegularSpace ((ℝ) ⊕ (ℝ))) ∧ (CompletelyRegularSpace ((ℝ) ⊕ (ℝ))) ∧ (NormalSpace ((ℝ) ⊕ (ℝ))) ∧
    (CompletelyNormalSpace ((ℝ) ⊕ (ℝ))) ∧ (PerfectlyNormalSpace ((ℝ) ⊕ (ℝ))) ∧ (¬(PreconnectedSpace
    ((ℝ) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace ((ℝ) ⊕ (ℝ))) ∧
    (LocallyPathConnectedSpace ((ℝ) ⊕ (ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ) ⊕
    (ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕ (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((ℝ) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace ((ℝ) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace ((ℝ) ⊕ (ℝ))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology ((ℝ) ⊕ (ℝ)))) ∧
    (TopologicalSpace.MetrizableSpace ((ℝ) ⊕ (ℝ))) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ) ⊕ (ℝ))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ) ⊕ (ℝ))) ∧ (¬(CompactSpace ((ℝ)
    ⊕ (ℝ)))) ∧ (ParacompactSpace ((ℝ) ⊕ (ℝ))) := ⟨fact2676, fact2677, fact2678, fact2679, fact2680,
    fact2681, fact2682, fact2683, fact2684, fact2685, fact2686, fact2687, fact2688, fact2689,
    fact2690, fact2691, fact2692, fact2694, fact2695, fact2693, fact2696, fact2697, fact2698,
    fact2699, fact2700, fact2701, fact2702, fact2703, fact2704, fact2705⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1153 : Core.studyRow ((ℝ) ⊕ (ℝ)) = (fun i ↦ (771810303 : Nat).testBit i.val) :=
  Core.mk_realises 771810303 (dec_true fact2676) (dec_true fact2677) (dec_true fact2678) (dec_true
    fact2679) (dec_true fact2680) (dec_true fact2681) (dec_true fact2682) (dec_true fact2683)
    (dec_true fact2684) (dec_true fact2685) (dec_false fact2686) (dec_false fact2687) (dec_false
    fact2688) (dec_true fact2689) (dec_true fact2690) (dec_true fact2691) (dec_false fact2692)
    (dec_false fact2694) (dec_false fact2695) (dec_false fact2693) (dec_false fact2696) (dec_false
    fact2697) (dec_false fact2698) (dec_false fact2699) (dec_false fact2700) (dec_true fact2701)
    (dec_true fact2702) (dec_true fact2703) (dec_false fact2704) (dec_true fact2705)

/-- Existence of the indicated topological profile. -/
theorem existsRow1153 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (771810303 : Nat).testBit i.val) :=
  ⟨((ℝ) ⊕ (ℝ)), inferInstance, realises1153⟩
-- 100000011000011000000000000111: sum(right-order-naturals, right-order-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1261 : (T0Space ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧ (¬(T1Space
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(T2Space ((Topology.WithUpper ℕ) ⊕
    (Topology.WithUpper ℕ)))) ∧ (¬(T25Space ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper
    ℕ)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧
    (¬(CompletelyRegularSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (NormalSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧ (CompletelyNormalSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧ (¬(PerfectlyNormalSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper
    ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (LocallyConnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧ (LocallyPathConnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper
    ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper
    ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper
    ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℕ) ⊕
    (Topology.WithUpper ℕ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TotallyDisconnectedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TotallySeparatedSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(ZeroDimensionalSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(DiscreteTopology ((Topology.WithUpper
    ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℕ) ⊕
    (Topology.WithUpper ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)))
    ∧ (CompactSpace ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) ∧ (ParacompactSpace
    ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ))) := ⟨fact2706, fact2707, fact2708, fact2709,
    fact2710, fact2711, fact2712, fact2713, fact2714, fact2715, fact2716, fact2717, fact2718,
    fact2719, fact2720, fact2722, fact2723, fact2724, fact2725, fact2726, fact2727, fact2729,
    fact2731, fact2732, fact2733, fact2735, fact2737, fact2738, fact2739, fact2740⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1261 : Core.studyRow ((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)) = (fun i ↦
    (939549057 : Nat).testBit i.val) :=
  Core.mk_realises 939549057 (dec_true fact2706) (dec_false fact2707) (dec_false fact2708)
    (dec_false fact2709) (dec_false fact2710) (dec_false fact2711) (dec_false fact2712) (dec_true
    fact2713) (dec_true fact2714) (dec_false fact2715) (dec_false fact2716) (dec_false fact2717)
    (dec_false fact2718) (dec_true fact2719) (dec_true fact2720) (dec_false fact2722) (dec_false
    fact2723) (dec_false fact2724) (dec_false fact2725) (dec_false fact2726) (dec_false fact2727)
    (dec_false fact2729) (dec_false fact2731) (dec_false fact2732) (dec_false fact2733) (dec_false
    fact2735) (dec_false fact2737) (dec_true fact2738) (dec_true fact2739) (dec_true fact2740)

/-- Existence of the indicated topological profile. -/
theorem existsRow1261 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939549057 : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕ) ⊕ (Topology.WithUpper ℕ)), inferInstance, realises1261⟩
-- 000000011011111000000000000111: indiscrete-loop-blowup(right-order-unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1280 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0
    : ℝ) 1))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 :
    ℝ) 1))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 :
    ℝ) 1))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0
    : ℝ) 1))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0
    : ℝ) 1)))) ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ)
    1)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0
    : ℝ) 1))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ)
    1)))) := ⟨fact981, fact983, fact987, fact989, fact991, fact986, fact994, fact996, fact998,
    fact1001, fact1003, fact1005, fact1007, fact1010, fact1012, fact1014, fact1016, fact1017,
    fact1020, fact1022, fact1024, fact1026, fact1028, fact1030, fact1032, fact1034, fact1036,
    fact2639, fact2741, fact2643⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1280 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper
    (Icc (0 : ℝ) 1))) = (fun i ↦ (939556224 : Nat).testBit i.val) :=
  Core.mk_realises 939556224 (dec_false fact981) (dec_false fact983) (dec_false fact987) (dec_false
    fact989) (dec_false fact991) (dec_false fact986) (dec_false fact994) (dec_true fact996)
    (dec_true fact998) (dec_false fact1001) (dec_true fact1003) (dec_true fact1005) (dec_true
    fact1007) (dec_true fact1010) (dec_true fact1012) (dec_false fact1014) (dec_false fact1016)
    (dec_false fact1017) (dec_false fact1020) (dec_false fact1022) (dec_false fact1024) (dec_false
    fact1026) (dec_false fact1028) (dec_false fact1030) (dec_false fact1032) (dec_false fact1034)
    (dec_false fact1036) (dec_true fact2639) (dec_true fact2741) (dec_true fact2643)

/-- Existence of the indicated topological profile. -/
theorem existsRow1280 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939556224 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))), inferInstance,
    realises1280⟩
-- 000000011000011100000000000111: sum(indiscrete-reals, right-order-unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1291 : (¬(T0Space ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(T1Space ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(T2Space
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(T25Space ((WithTopology
    (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) ∧ (¬(RegularSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(CompletelyRegularSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (NormalSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (CompletelyNormalSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(PreconnectedSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0
    : ℝ) 1))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (LocallyConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (LocallyPathConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(DiscreteTopology ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (CompactSpace ((WithTopology
    (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (ParacompactSpace ((WithTopology (ℝ) ⊤) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1)))) := ⟨fact2742, fact2743, fact2744, fact2745, fact2746,
    fact2747, fact2748, fact2749, fact2750, fact2751, fact2753, fact2754, fact2755, fact2756,
    fact2757, fact2758, fact2759, fact2760, fact2761, fact2762, fact2763, fact2764, fact2765,
    fact2766, fact2767, fact2768, fact2769, fact2770, fact2771, fact2772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1291 : Core.studyRow ((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))
    = (fun i ↦ (939581824 : Nat).testBit i.val) :=
  Core.mk_realises 939581824 (dec_false fact2742) (dec_false fact2743) (dec_false fact2744)
    (dec_false fact2745) (dec_false fact2746) (dec_false fact2747) (dec_false fact2748) (dec_true
    fact2749) (dec_true fact2750) (dec_false fact2751) (dec_false fact2753) (dec_false fact2754)
    (dec_false fact2755) (dec_true fact2756) (dec_true fact2757) (dec_true fact2758) (dec_false
    fact2759) (dec_false fact2760) (dec_false fact2761) (dec_false fact2762) (dec_false fact2763)
    (dec_false fact2764) (dec_false fact2765) (dec_false fact2766) (dec_false fact2767) (dec_false
    fact2768) (dec_false fact2769) (dec_true fact2770) (dec_true fact2771) (dec_true fact2772)

/-- Existence of the indicated topological profile. -/
theorem existsRow1291 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581824 : Nat).testBit i.val) :=
  ⟨((WithTopology (ℝ) ⊤) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))), inferInstance, realises1291⟩
-- 100000011000011100000000000111: sum(right-order-unit-interval, right-order-unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1292 : (T0Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0
    : ℝ) 1)))) ∧ (¬(T1Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 :
    ℝ) 1))))) ∧ (¬(T2Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(T25Space ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper (Icc (0 : ℝ) 1))
    ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(RegularSpace ((Topology.WithUpper (Icc (0 : ℝ)
    1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper
    (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (NormalSpace ((Topology.WithUpper
    (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (CompletelyNormalSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (¬(PerfectlyNormalSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 :
    ℝ) 1))))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Topology.WithUpper (Icc (0 :
    ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (LocallyConnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1)))) ∧ (LocallyPathConnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1)))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper (Icc (0 :
    ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TotallyDisconnectedSpace ((Topology.WithUpper (Icc
    (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TotallySeparatedSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(ZeroDimensionalSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 :
    ℝ) 1))))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(DiscreteTopology ((Topology.WithUpper (Icc (0 : ℝ)
    1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕
    (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧ (CompactSpace
    ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1)))) ∧
    (ParacompactSpace ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ)
    1)))) := ⟨fact2773, fact2774, fact2775, fact2776, fact2777, fact2778, fact2779, fact2780,
    fact2781, fact2782, fact2783, fact2784, fact2785, fact2786, fact2787, fact2788, fact2789,
    fact2790, fact2791, fact2792, fact2793, fact2794, fact2795, fact2796, fact2797, fact2798,
    fact2799, fact2800, fact2801, fact2802⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1292 : Core.studyRow ((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper
    (Icc (0 : ℝ) 1))) = (fun i ↦ (939581825 : Nat).testBit i.val) :=
  Core.mk_realises 939581825 (dec_true fact2773) (dec_false fact2774) (dec_false fact2775)
    (dec_false fact2776) (dec_false fact2777) (dec_false fact2778) (dec_false fact2779) (dec_true
    fact2780) (dec_true fact2781) (dec_false fact2782) (dec_false fact2783) (dec_false fact2784)
    (dec_false fact2785) (dec_true fact2786) (dec_true fact2787) (dec_true fact2788) (dec_false
    fact2789) (dec_false fact2790) (dec_false fact2791) (dec_false fact2792) (dec_false fact2793)
    (dec_false fact2794) (dec_false fact2795) (dec_false fact2796) (dec_false fact2797) (dec_false
    fact2798) (dec_false fact2799) (dec_true fact2800) (dec_true fact2801) (dec_true fact2802)

/-- Existence of the indicated topological profile. -/
theorem existsRow1292 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581825 : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper (Icc (0 : ℝ) 1)) ⊕ (Topology.WithUpper (Icc (0 : ℝ) 1))), inferInstance,
    realises1292⟩
-- 100000011011011000100000000111: right-order-naturals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1352 : (T0Space (Topology.WithUpper ℕ)) ∧ (¬(T1Space (Topology.WithUpper ℕ))) ∧
    (¬(T2Space (Topology.WithUpper ℕ))) ∧ (¬(T25Space (Topology.WithUpper ℕ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper ℕ))) ∧ (¬(RegularSpace
    (Topology.WithUpper ℕ))) ∧ (¬(CompletelyRegularSpace (Topology.WithUpper ℕ))) ∧ (NormalSpace
    (Topology.WithUpper ℕ)) ∧ (CompletelyNormalSpace (Topology.WithUpper ℕ)) ∧
    (¬(PerfectlyNormalSpace (Topology.WithUpper ℕ))) ∧ (PreconnectedSpace (Topology.WithUpper ℕ)) ∧
    (TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℕ)) ∧
    (¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℕ))) ∧ (LocallyConnectedSpace
    (Topology.WithUpper ℕ)) ∧ (LocallyPathConnectedSpace (Topology.WithUpper ℕ)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℕ))) ∧
    (¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℕ))) ∧
    (¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℕ))) ∧
    (TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℕ)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper ℕ))) ∧
    (¬(TotallyDisconnectedSpace (Topology.WithUpper ℕ))) ∧ (¬(TotallySeparatedSpace
    (Topology.WithUpper ℕ))) ∧ (¬(ZeroDimensionalSpace (Topology.WithUpper ℕ))) ∧
    (¬(TopologyByExample.ScatteredSpace (Topology.WithUpper ℕ))) ∧ (¬(DiscreteTopology
    (Topology.WithUpper ℕ))) ∧ (¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℕ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℕ))) ∧
    (TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℕ)) ∧ (CompactSpace
    (Topology.WithUpper ℕ)) ∧ (ParacompactSpace (Topology.WithUpper ℕ)) := ⟨Shared03.fact1082,
    Shared03.fact1094, Shared03.fact1095, Shared03.fact1096, Shared03.fact1081, Shared03.fact1068,
    Shared03.fact1069, Shared03.fact1084, Shared03.fact1066, Shared03.fact1092, Shared03.fact1072,
    Shared03.fact1071, fact897, Shared03.fact1086, Shared03.fact1085, fact2721, fact2804,
    Shared03.fact1088, Shared03.fact1079, Shared03.fact1093, fact661, fact2728, fact2730,
    Shared03.fact1087, Shared03.fact1077, fact2734, fact2736, Shared03.fact1076, Shared03.fact1064,
    Shared03.fact1090⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1352 : Core.studyRow (Topology.WithUpper ℕ) = (fun i ↦ (939814273 : Nat).testBit
    i.val) :=
  Core.mk_realises 939814273 (dec_true Shared03.fact1082) (dec_false Shared03.fact1094) (dec_false
    Shared03.fact1095) (dec_false Shared03.fact1096) (dec_false Shared03.fact1081) (dec_false
    Shared03.fact1068) (dec_false Shared03.fact1069) (dec_true Shared03.fact1084) (dec_true
    Shared03.fact1066) (dec_false Shared03.fact1092) (dec_true Shared03.fact1072) (dec_true
    Shared03.fact1071) (dec_false fact897) (dec_true Shared03.fact1086) (dec_true
    Shared03.fact1085) (dec_false fact2721) (dec_false fact2804) (dec_false Shared03.fact1088)
    (dec_true Shared03.fact1079) (dec_false Shared03.fact1093) (dec_false fact661) (dec_false
    fact2728) (dec_false fact2730) (dec_false Shared03.fact1087) (dec_false Shared03.fact1077)
    (dec_false fact2734) (dec_false fact2736) (dec_true Shared03.fact1076) (dec_true
    Shared03.fact1064) (dec_true Shared03.fact1090)

/-- Existence of the indicated topological profile. -/
theorem existsRow1352 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939814273 : Nat).testBit i.val) :=
  ⟨(Topology.WithUpper ℕ), inferInstance, realises1352⟩
-- 100000011011011000100001000111: open-extension(right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1426 : (T0Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace (TopologyByExample.OpenExtension (Topology.WithUpper
    ℕᵒᵈ))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper
    ℕᵒᵈ))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ))) ∧ (LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ))) := ⟨fact2805, fact2806, fact2807,
    fact2808, fact2809, fact2810, fact2811, fact2812, fact2813, fact2814, fact2815, fact2816,
    fact2820, fact2821, fact2822, fact2823, fact2824, fact2825, fact2826, fact2827, fact2828,
    fact2829, fact2830, fact2817, fact2818, fact2831, fact2832, fact2834, fact2835, fact2836⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1426 : Core.studyRow (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)) =
    (fun i ↦ (948202881 : Nat).testBit i.val) :=
  Core.mk_realises 948202881 (dec_true fact2805) (dec_false fact2806) (dec_false fact2807)
    (dec_false fact2808) (dec_false fact2809) (dec_false fact2810) (dec_false fact2811) (dec_true
    fact2812) (dec_true fact2813) (dec_false fact2814) (dec_true fact2815) (dec_true fact2816)
    (dec_false fact2820) (dec_true fact2821) (dec_true fact2822) (dec_false fact2823) (dec_false
    fact2824) (dec_false fact2825) (dec_true fact2826) (dec_false fact2827) (dec_false fact2828)
    (dec_false fact2829) (dec_false fact2830) (dec_true fact2817) (dec_false fact2818) (dec_false
    fact2831) (dec_false fact2832) (dec_true fact2834) (dec_true fact2835) (dec_true fact2836)

/-- Existence of the indicated topological profile. -/
theorem existsRow1426 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948202881 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ)), inferInstance, realises1426⟩
-- 100000011011011010100001000111: right-order-reverse-well-ordered

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1427 : (T0Space (Topology.WithUpper (Fin 3))) ∧ (¬(T1Space (Topology.WithUpper (Fin
    3)))) ∧ (¬(T2Space (Topology.WithUpper (Fin 3)))) ∧ (¬(T25Space (Topology.WithUpper (Fin 3))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper (Fin 3)))) ∧
    (¬(RegularSpace (Topology.WithUpper (Fin 3)))) ∧ (¬(CompletelyRegularSpace (Topology.WithUpper
    (Fin 3)))) ∧ (NormalSpace (Topology.WithUpper (Fin 3))) ∧ (CompletelyNormalSpace
    (Topology.WithUpper (Fin 3))) ∧ (¬(PerfectlyNormalSpace (Topology.WithUpper (Fin 3)))) ∧
    (PreconnectedSpace (Topology.WithUpper (Fin 3))) ∧ (TopologyByExample.PathPreconnectedSpace
    (Topology.WithUpper (Fin 3))) ∧ (¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper (Fin
    3)))) ∧ (LocallyConnectedSpace (Topology.WithUpper (Fin 3))) ∧ (LocallyPathConnectedSpace
    (Topology.WithUpper (Fin 3))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (Topology.WithUpper (Fin 3)))) ∧ (TopologyByExample.BiconnectedSpace (Topology.WithUpper (Fin
    3))) ∧ (¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper (Fin 3)))) ∧
    (TopologyByExample.StronglyConnectedSpace (Topology.WithUpper (Fin 3))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper (Fin 3)))) ∧
    (¬(TotallyDisconnectedSpace (Topology.WithUpper (Fin 3)))) ∧ (¬(TotallySeparatedSpace
    (Topology.WithUpper (Fin 3)))) ∧ (¬(ZeroDimensionalSpace (Topology.WithUpper (Fin 3)))) ∧
    (TopologyByExample.ScatteredSpace (Topology.WithUpper (Fin 3))) ∧ (¬(DiscreteTopology
    (Topology.WithUpper (Fin 3)))) ∧ (¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper (Fin
    3)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper (Fin 3)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper (Fin 3))) ∧ (CompactSpace
    (Topology.WithUpper (Fin 3))) ∧ (ParacompactSpace (Topology.WithUpper (Fin 3))) := ⟨fact2837,
    fact2843, fact2845, fact2846, fact2848, fact2852, fact2853, fact2855, fact2854, fact2858,
    fact2839, fact2859, fact2860, fact2862, fact2863, fact2864, fact2838, fact2861, fact2847,
    fact2865, fact2866, fact2867, fact2868, fact2840, fact2869, fact2870, fact2871, fact2874,
    fact2844, fact2875⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1427 : Core.studyRow (Topology.WithUpper (Fin 3)) = (fun i ↦ (948268417 :
    Nat).testBit i.val) :=
  Core.mk_realises 948268417 (dec_true fact2837) (dec_false fact2843) (dec_false fact2845)
    (dec_false fact2846) (dec_false fact2848) (dec_false fact2852) (dec_false fact2853) (dec_true
    fact2855) (dec_true fact2854) (dec_false fact2858) (dec_true fact2839) (dec_true fact2859)
    (dec_false fact2860) (dec_true fact2862) (dec_true fact2863) (dec_false fact2864) (dec_true
    fact2838) (dec_false fact2861) (dec_true fact2847) (dec_false fact2865) (dec_false fact2866)
    (dec_false fact2867) (dec_false fact2868) (dec_true fact2840) (dec_false fact2869) (dec_false
    fact2870) (dec_false fact2871) (dec_true fact2874) (dec_true fact2844) (dec_true fact2875)

/-- Existence of the indicated topological profile. -/
theorem existsRow1427 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948268417 : Nat).testBit i.val) :=
  ⟨(Topology.WithUpper (Fin 3)), inferInstance, realises1427⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13
