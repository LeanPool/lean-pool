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
import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
public import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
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
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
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
import LeanPool.TopologyByExample.Theorems.TangentDiscArcs
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UpperPlaneMetacompactExamples
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic10 _ _ _ fact1099 fact1103 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(ParacompactSpace (sp11)) :=
  propLogic179 _ _ fact1105 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) (Y :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : T0Space TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : T0Space (sp25) :=
  propLogic178 _ _ fact1107 fact1107 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

private theorem fact1109 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(CompactSpace TopologyByExample.OmegaOneTailBernstein) :=
    TopologyByExample.OmegaOneTailBernstein.not_compactSpace

private theorem fact1111 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic7 _ _ _ fact1109 fact1110 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

private theorem condition1112 : Nonempty TopologyByExample.OmegaOneTailBernstein := by
  have h2541 : Nonempty TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.nonempty
  exact h2541

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(T1Space TopologyByExample.OmegaOneTailBernstein) :=
  have _h2542 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  propLogic1 _ _ fact1111 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(T1Space (sp25)) :=
  propLogic179 _ _ fact1113 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailBernstein :=
  propLogic3 _ _ fact1109 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailBernstein) :=
    TopologyByExample.OmegaOneTailBernstein.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(T2Space TopologyByExample.OmegaOneTailBernstein) :=
  propLogic10 _ _ _ fact1115 fact1116 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(T2Space (sp25)) :=
  propLogic179 _ _ fact1117 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(T25Space TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1117 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(T25Space (sp25)) :=
  propLogic179 _ _ fact1119 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailBernstein :=
  propLogic3 _ _ fact1109 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailBernstein) :=
    TopologyByExample.OmegaOneTailBernstein.not_biconnectedSpace

private theorem fact1123 : ¬(Subsingleton TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1122 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic12 _ _ _ fact1121 fact1123 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic179 _ _ fact1124 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

private theorem fact1126 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1110 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

private theorem fact1127 : ¬(R0Space TopologyByExample.OmegaOneTailBernstein) :=
  propLogic7 _ _ _ fact1109 fact1126 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(RegularSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1127 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(RegularSpace (sp25)) :=
  propLogic179 _ _ fact1128 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic2 _ _ _ fact1121 fact1126 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic179 _ _ fact1130 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : CompletelyNormalSpace TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : NormalSpace TopologyByExample.OmegaOneTailBernstein :=
  propLogic4 _ _ fact1132 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : NormalSpace (sp25) :=
  propLogic178 _ _ fact1133 fact1133 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : CompletelyNormalSpace (sp25) :=
  propLogic178 _ _ fact1132 fact1132 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic0 _ _ fact1127 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic179 _ _ fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(PreconnectedSpace (sp25)) :=
  have _h2586 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h2587 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  have _h2590 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h2591 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic0 _ _ fact1139 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : LocallyConnectedSpace TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : LocallyConnectedSpace (sp25) :=
  propLogic178 _ _ fact1141 fact1141 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(LocallyPathConnectedSpace TopologyByExample.OmegaOneTailBernstein) :=
    TopologyByExample.OmegaOneTailBernstein.not_locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic179 _ _ fact1143 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic0 _ _ fact1143 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic179 _ _ fact1145 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  propLogic0 _ _ fact1138 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic8 _ _ _ fact1142 fact1139 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  have _h2608 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h2609 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic48 _ _ _ fact1115 fact1123 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic179 _ _ fact1150 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailBernstein) :=
    TopologyByExample.OmegaOneTailBernstein.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailBernstein) :=
  propLogic0 _ _ fact1152 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic27 _ _ _ fact1141 fact1153 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic179 _ _ fact1154 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1117 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic179 _ _ fact1156 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic9 _ _ _ fact1141 fact1143 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic179 _ _ fact1158 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic179 _ _ fact1152 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(DiscreteTopology (sp25)) :=
  propLogic179 _ _ fact1153 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

private theorem fact1162 : CountablyCompactSpace TopologyByExample.OmegaOneTailBernstein :=
    TopologyByExample.OmegaOneTailBernstein.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailBernstein) :=
  propLogic10 _ _ _ fact1162 fact1110 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic0 _ _ fact1163 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic179 _ _ fact1164 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic8 _ _ _ fact1141 fact1143 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic179 _ _ fact1166 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailBernstein :=
  propLogic4 _ _ fact1162 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailBernstein :=
  propLogic3 _ _ fact1168 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic178 _ _ fact1169 fact1169 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(CompactSpace (sp25)) :=
  propLogic179 _ _ fact1110 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(ParacompactSpace (sp25)) :=
  propLogic179 _ _ fact1163 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : T0Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact162 fact874
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : T1Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact167 fact871
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : T2Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact176 fact870
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : T25Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact192 fact880
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : TopologyByExample.FunctionallyHausdorffSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact163 fact882
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : RegularSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact366 fact879
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : CompletelyRegularSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact346 fact878
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(NormalSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact873 fact888 («conditional_rule.wedge-normal» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact873 fact890
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : PreconnectedSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact351 fact896
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : LocallyConnectedSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact178 fact951
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.PseudocompactSpace TopologyByExample.Niemytzki) :=
    TopologyByExample.Niemytzki.not_pseudocompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Niemytzki)
    :=
  propLogic1 _ _ fact1189 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Niemytzki) :=
  propLogic8 _ _ _ fact895 fact1190 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Niemytzki) :=
  propLogic1 _ _ fact1191 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Niemytzki)))

private theorem condition1193 : Nontrivial (OnePoint TopologyByExample.LongRay) := by
  have h2692 : Nontrivial (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h2692

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h2693 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition1193
  propLogic69 _ _ _ _ _ _ Shared03.fact337 fact873 Shared03.fact351 fact896 fact1192
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact1194 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(DiscreteTopology (sp15)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact873 Shared00.fact158 fact920
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(CompactSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact873 fact978 («conditional_rule.wedge-compact» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(ParacompactSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact873 fact923 («conditional_rule.wedge-paracompact» (X
    := (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(T0Space (sp5)) :=
  propLogic47 _ _ Shared01.fact1072 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(T1Space (sp5)) :=
  propLogic1 _ _ fact1208 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic45 _ _ _ Shared01.fact1072 Shared01.fact1069
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic24 _ _ Shared01.fact1072 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(T2Space (sp5)) :=
  propLogic10 _ _ _ fact1210 fact1211 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(T25Space (sp5)) :=
  propLogic1 _ _ fact1212 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(RegularSpace (sp5)) :=
  propLogic46 _ _ _ Shared01.fact1072 Shared01.fact1078
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic44 _ _ _ Shared01.fact1072 Shared01.fact1068
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : NormalSpace (sp5) :=
  propLogic45 _ _ _ Shared01.fact1072 Shared01.fact1075
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic44 _ _ _ Shared01.fact1072 Shared01.fact1067
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic46 _ _ _ Shared01.fact1072 Shared01.fact1077
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : PreconnectedSpace (sp5) :=
  propLogic43 _ _ _ Shared01.fact1072 Shared01.fact1070
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : LocallyConnectedSpace (sp5) :=
  propLogic45 _ _ _ Shared01.fact1072 Shared01.fact1073
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic46 _ _ _ Shared01.fact1072 Shared01.fact1074
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic47 _ _ Shared01.fact1072
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic24 _ _ Shared01.fact1072 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact1224 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic47 _ _ Shared01.fact1072
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic47 _ _ Shared01.fact1072
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic0 _ _ fact1227 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic1 _ _ fact1212 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic47 _ _ Shared01.fact1072 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic0 _ _ fact1208 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp5)))

private theorem fact1232 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic107 _ _ Shared01.fact607 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact1233 : ¬(WeaklyLocallyCompactSpace (sp5)) :=
  propLogic46 _ _ _ Shared01.fact1072 fact1232
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(DiscreteTopology (sp5)) :=
  propLogic0 _ _ fact1233 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic0 _ _ fact1215 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic8 _ _ _ fact1221 fact1222 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic43 _ _ _ Shared01.fact1072 Shared01.fact1071
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(CompactSpace (sp5)) :=
  propLogic44 _ _ _ Shared01.fact1072 Shared01.fact1066
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(ParacompactSpace (sp5)) :=
  propLogic46 _ _ _ Shared01.fact1072 Shared01.fact1076
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : T0Space (sp54) :=
  propLogic105 _ _ fact189 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(T1Space (sp54)) :=
  propLogic107 _ _ fact195 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(T2Space (sp54)) :=
  propLogic32 _ _ fact199 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(T25Space (sp54)) :=
  propLogic107 _ _ fact201 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic107 _ _ fact206 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(RegularSpace (sp54)) :=
  propLogic32 _ _ fact210 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic107 _ _ fact212 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : NormalSpace (sp54) :=
  propLogic80 _ _ _ fact214 fact1040 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic32 _ _ fact216 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic13 _ _ fact218 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : PreconnectedSpace (sp54) :=
  propLogic3 _ _ fact1250 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : TopologyByExample.ArcConnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : LocallyConnectedSpace (sp54) :=
  propLogic4 _ _ fact224 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic32 _ _ fact226 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact1254 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  have _h2818 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact1256 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h2823 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact1241 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact1241 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic1 _ _ fact1242 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h2832 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h2835 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic32 _ _ fact245 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(DiscreteTopology (sp54)) :=
  propLogic0 _ _ fact1264 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic32 _ _ fact247 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic105 _ _ fact1041 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(CompactSpace (sp54)) :=
  propLogic32 _ _ fact192 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(ParacompactSpace (sp54)) :=
  propLogic13 _ _ fact252 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(T0Space (sp13)) :=
  propLogic93 _ _ _ fact925 («conditional_rule.sum-t0» (X := (TopologyByExample.Niemytzki)) (Y :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(T1Space (sp13)) :=
  propLogic93 _ _ _ fact927 («conditional_rule.sum-t1» (X := (TopologyByExample.Niemytzki)) (Y :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(T2Space (sp13)) :=
  propLogic93 _ _ _ fact931 («conditional_rule.sum-t2» (X := (TopologyByExample.Niemytzki)) (Y :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(T25Space (sp13)) :=
  propLogic93 _ _ _ fact933 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Niemytzki)) (Y
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic93 _ _ _ fact935 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : RegularSpace (sp13) :=
  propLogic137 _ _ _ fact879 fact937 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : CompletelyRegularSpace (sp13) :=
  propLogic137 _ _ _ fact878 fact939 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(NormalSpace (sp13)) :=
  propLogic93 _ _ _ fact941 («conditional_rule.sum-normal» (X := (TopologyByExample.Niemytzki)) (Y
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic93 _ _ _ fact943 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic93 _ _ _ fact945 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(PreconnectedSpace (sp13)) :=
  have _h2870 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h2871 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Niemytzki)) (Y :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  have _h2874 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h2875 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Niemytzki)) (Y
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic0 _ _ fact1281 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : LocallyConnectedSpace (sp13) :=
  propLogic137 _ _ _ fact951 fact952 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : LocallyPathConnectedSpace (sp13) :=
  propLogic137 _ _ _ fact904 fact929 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact930 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic0 _ _ fact1280 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact1283 fact1281 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  have _h2890 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h2891 : Nonempty (sp51) := condition947
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Niemytzki))
    (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact961 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic93 _ _ _ fact963 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic93 _ _ _ fact965 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic93 _ _ _ fact967 («conditional_rule.sum-scattered» (X := (TopologyByExample.Niemytzki))
    (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(DiscreteTopology (sp13)) :=
  propLogic93 _ _ _ fact970 («conditional_rule.sum-discrete» (X := (TopologyByExample.Niemytzki))
    (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic93 _ _ _ fact972 («conditional_rule.sum-metrizable» (X := (TopologyByExample.Niemytzki))
    (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic93 _ _ _ fact974 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic137 _ _ _ fact920 fact976 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(CompactSpace (sp13)) :=
  propLogic93 _ _ _ fact979 («conditional_rule.sum-compact» (X := (TopologyByExample.Niemytzki)) (Y
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(ParacompactSpace (sp13)) :=
  propLogic93 _ _ _ fact981 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Niemytzki)) (Y := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(T0Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(T0Space (sp6)) :=
  propLogic179 _ _ fact1300 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(T1Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1300 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(T1Space (sp6)) :=
  propLogic179 _ _ fact1302 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(T2Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic10 _ _ _ fact1304 fact1305 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(T2Space (sp6)) :=
  propLogic179 _ _ fact1306 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(T25Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1306 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(T25Space (sp6)) :=
  propLogic179 _ _ fact1308 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

private theorem fact1310 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact1310 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_biconnectedSpace

private theorem fact1313 : ¬(Subsingleton TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1312 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic12 _ _ _ fact1311 fact1313 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic179 _ _ fact1314 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(RegularSpace TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)
    := TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(RegularSpace (sp6)) :=
  propLogic179 _ _ fact1316 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1316 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic179 _ _ fact1318 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : NormalSpace TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact1310 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : NormalSpace (sp6) :=
  propLogic178 _ _ fact1320 fact1320 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic179 _ _ fact1322 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1322 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic179 _ _ fact1324 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

private theorem condition1326 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    by
  have h2954 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.nonempty
  exact h2954

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(PreconnectedSpace (sp6)) :=
  have _h2955 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  have _h2956 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  have _h2959 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  have _h2960 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic0 _ _ fact1328 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : LocallyConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact1304 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : LocallyConnectedSpace (sp6) :=
  propLogic178 _ _ fact1330 fact1330 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : LocallyPathConnectedSpace (sp6) :=
  propLogic178 _ _ fact1304 fact1304 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic179 _ _ fact1305 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic0 _ _ fact1327 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic8 _ _ _ fact1331 fact1328 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  have _h2977 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  have _h2978 : Nonempty TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop := condition1326
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1302 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic179 _ _ fact1337 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1302 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic179 _ _ fact1339 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1306 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic179 _ _ fact1341 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1318 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic179 _ _ fact1343 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1300 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic179 _ _ fact1345 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(DiscreteTopology
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1305 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(DiscreteTopology (sp6)) :=
  propLogic179 _ _ fact1347 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1316 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic179 _ _ fact1349 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1349 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic179 _ _ fact1351 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

private theorem fact1353 : CountablyCompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.countablyCompactSpace

private theorem fact1354 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic4 _ _ fact1353 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact1354 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic178 _ _ fact1355 fact1355 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(CompactSpace TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)
    := TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(CompactSpace (sp6)) :=
  propLogic179 _ _ fact1357 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(ParacompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic10 _ _ _ fact1353 fact1357 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(ParacompactSpace (sp6)) :=
  propLogic179 _ _ fact1359 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(T0Space TopologyByExample.OmegaOneTailIndiscretePair) :=
    TopologyByExample.OmegaOneTailIndiscretePair.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(T0Space (sp18)) :=
  propLogic179 _ _ fact1361 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(T1Space TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1361 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(T1Space (sp18)) :=
  propLogic179 _ _ fact1363 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(T2Space TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1363 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(T2Space (sp18)) :=
  propLogic179 _ _ fact1365 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(T25Space TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1365 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(T25Space (sp18)) :=
  propLogic179 _ _ fact1367 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

private theorem fact1369 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair :=
    TopologyByExample.OmegaOneTailIndiscretePair.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic3 _ _ fact1369 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
    TopologyByExample.OmegaOneTailIndiscretePair.not_biconnectedSpace

private theorem fact1372 : ¬(Subsingleton TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1371 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic12 _ _ _ fact1370 fact1372 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic179 _ _ fact1373 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(RegularSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
    TopologyByExample.OmegaOneTailIndiscretePair.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(RegularSpace (sp18)) :=
  propLogic179 _ _ fact1375 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1375 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic179 _ _ fact1377 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : CompletelyNormalSpace TopologyByExample.OmegaOneTailIndiscretePair :=
    TopologyByExample.OmegaOneTailIndiscretePair.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : NormalSpace TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic4 _ _ fact1379 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : NormalSpace (sp18) :=
  propLogic178 _ _ fact1380 fact1380 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : CompletelyNormalSpace (sp18) :=
  propLogic178 _ _ fact1379 fact1379 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

private theorem fact1383 : ¬(R0Space TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic27 _ _ _ fact1380 fact1377 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1383 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic179 _ _ fact1384 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

private theorem condition1386 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := by
  have h3065 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair :=
    TopologyByExample.OmegaOneTailIndiscretePair.nonempty
  exact h3065

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(PreconnectedSpace (sp18)) :=
  have _h3066 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  have _h3067 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  have _h3070 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  have _h3071 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic0 _ _ fact1388 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : LocallyPathConnectedSpace TopologyByExample.OmegaOneTailIndiscretePair
    := TopologyByExample.OmegaOneTailIndiscretePair.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : LocallyConnectedSpace TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic3 _ _ fact1390 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : LocallyConnectedSpace (sp18) :=
  propLogic178 _ _ fact1391 fact1391 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : LocallyPathConnectedSpace (sp18) :=
  propLogic178 _ _ fact1390 fact1390 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
    TopologyByExample.OmegaOneTailIndiscretePair.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic7 _ _ _ fact1369 fact1394 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic179 _ _ fact1395 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic0 _ _ fact1387 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic8 _ _ _ fact1392 fact1388 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  have _h3090 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  have _h3091 : Nonempty TopologyByExample.OmegaOneTailIndiscretePair := condition1386
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1363 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic179 _ _ fact1400 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1363 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic179 _ _ fact1402 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1365 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic179 _ _ fact1404 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1377 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic179 _ _ fact1406 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1361 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic179 _ _ fact1408 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1375 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1410 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(DiscreteTopology (sp18)) :=
  propLogic179 _ _ fact1411 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic179 _ _ fact1410 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic0 _ _ fact1410 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic179 _ _ fact1414 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

private theorem fact1416 : CountablyCompactSpace TopologyByExample.OmegaOneTailIndiscretePair :=
    TopologyByExample.OmegaOneTailIndiscretePair.countablyCompactSpace

private theorem fact1417 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic4 _ _ fact1416 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic3 _ _ fact1417 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic178 _ _ fact1418 fact1418 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(CompactSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
    TopologyByExample.OmegaOneTailIndiscretePair.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(CompactSpace (sp18)) :=
  propLogic179 _ _ fact1420 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic10 _ _ _ fact1416 fact1420 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(ParacompactSpace (sp18)) :=
  propLogic179 _ _ fact1422 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)) (Y :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : T0Space TopologyByExample.OmegaOneTailCirclePlusPoint :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : T0Space (sp16) :=
  propLogic178 _ _ fact1424 fact1424 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem fact1426 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(CompactSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.not_compactSpace

private theorem fact1428 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic7 _ _ _ fact1426 fact1427 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem condition1429 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := by
  have h3143 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.nonempty
  exact h3143

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(T1Space TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  have _h3144 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  propLogic1 _ _ fact1428 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(T1Space (sp16)) :=
  propLogic179 _ _ fact1430 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic3 _ _ fact1426 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(T2Space TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic10 _ _ _ fact1432 fact1433 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(T2Space (sp16)) :=
  propLogic179 _ _ fact1434 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(T25Space TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1434 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(T25Space (sp16)) :=
  propLogic179 _ _ fact1436 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic3 _ _ fact1426 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.not_biconnectedSpace

private theorem fact1440 : ¬(Subsingleton TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1439 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic12 _ _ _ fact1438 fact1440 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic179 _ _ fact1441 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem fact1443 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1427 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem fact1444 : ¬(R0Space TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic7 _ _ _ fact1426 fact1443 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(RegularSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1444 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(RegularSpace (sp16)) :=
  propLogic179 _ _ fact1445 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailCirclePlusPoint)
    :=
  propLogic2 _ _ _ fact1438 fact1443 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic179 _ _ fact1447 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : CompletelyNormalSpace TopologyByExample.OmegaOneTailCirclePlusPoint :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : NormalSpace TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic4 _ _ fact1449 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : NormalSpace (sp16) :=
  propLogic178 _ _ fact1450 fact1450 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : CompletelyNormalSpace (sp16) :=
  propLogic178 _ _ fact1449 fact1449 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic0 _ _ fact1444 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic179 _ _ fact1453 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(PreconnectedSpace (sp16)) :=
  have _h3188 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  have _h3189 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  have _h3192 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  have _h3193 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic0 _ _ fact1456 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : LocallyPathConnectedSpace TopologyByExample.OmegaOneTailCirclePlusPoint
    := TopologyByExample.OmegaOneTailCirclePlusPoint.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : LocallyConnectedSpace TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic3 _ _ fact1458 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : LocallyConnectedSpace (sp16) :=
  propLogic178 _ _ fact1459 fact1459 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : LocallyPathConnectedSpace (sp16) :=
  propLogic178 _ _ fact1458 fact1458 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic7 _ _ _ fact1426 fact1433 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic179 _ _ fact1462 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic0 _ _ fact1455 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic8 _ _ _ fact1460 fact1456 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  have _h3212 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  have _h3213 : Nonempty TopologyByExample.OmegaOneTailCirclePlusPoint := condition1429
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic0 _ _ fact1467 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic10 _ _ _ fact1458 fact1468 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic179 _ _ fact1469 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic27 _ _ _ fact1459 fact1468 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic179 _ _ fact1471 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1434 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic179 _ _ fact1473 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem fact1475 : CountablyCompactSpace TopologyByExample.OmegaOneTailCirclePlusPoint :=
    TopologyByExample.OmegaOneTailCirclePlusPoint.countablyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic10 _ _ _ fact1475 fact1427 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic9 _ _ _ fact1459 fact1476 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic179 _ _ fact1477 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic179 _ _ fact1467 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(DiscreteTopology (sp16)) :=
  propLogic179 _ _ fact1468 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic0 _ _ fact1476 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic179 _ _ fact1481 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic0 _ _ fact1481 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic179 _ _ fact1483 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

private theorem fact1485 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic4 _ _ fact1475 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic3 _ _ fact1485 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic178 _ _ fact1486 fact1486 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(CompactSpace (sp16)) :=
  propLogic179 _ _ fact1427 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(ParacompactSpace (sp16)) :=
  propLogic179 _ _ fact1476 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) (Y :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(T0Space (sp52)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(T1Space (sp52)) :=
  propLogic1 _ _ fact1490 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic45 _ _ _ fact873 fact895 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic24 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(T2Space (sp52)) :=
  propLogic10 _ _ _ fact1492 fact1493 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(T25Space (sp52)) :=
  propLogic1 _ _ fact1494 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic0 _ _ fact1495 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : RegularSpace (sp52) :=
  propLogic45 _ _ _ fact873 fact879 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : CompletelyRegularSpace (sp52) :=
  propLogic43 _ _ _ fact873 fact878 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(NormalSpace (sp52)) :=
  propLogic46 _ _ _ fact873 fact888 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic44 _ _ _ fact873 fact890 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic46 _ _ _ fact873 fact893 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : PreconnectedSpace (sp52) :=
  propLogic43 _ _ _ fact873 fact896 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : LocallyConnectedSpace (sp52) :=
  propLogic45 _ _ _ fact873 fact951 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : LocallyPathConnectedSpace (sp52) :=
  propLogic45 _ _ _ fact873 fact904
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic24 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1506 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1509 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact1494 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic0 _ _ fact1490 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp52)))

private theorem fact1514 : ¬(WeaklyLocallyCompactSpace (sp52)) :=
  propLogic46 _ _ _ fact873 fact905
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact1514 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1501 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1516 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic43 _ _ _ fact873 fact920
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(CompactSpace (sp52)) :=
  propLogic44 _ _ _ fact873 fact978 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(ParacompactSpace (sp52)) :=
  propLogic46 _ _ _ fact873 fact923 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.Niemytzki)))

private theorem fact1521 : TopologyByExample.HasClosedPoint (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(T0Space (sp10)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(T1Space (sp10)) :=
  propLogic1 _ _ fact1522 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic45 _ _ _ fact1521 fact1524 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic24 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(T2Space (sp10)) :=
  propLogic10 _ _ _ fact1525 fact1526 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(T25Space (sp10)) :=
  propLogic1 _ _ fact1527 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic0 _ _ fact1528 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp10)))

private theorem fact1530 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(CompactSpace TopologyByExample.OmegaOneTailHalfDisc) :=
    TopologyByExample.OmegaOneTailHalfDisc.not_compactSpace

private theorem fact1532 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1531 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem fact1533 : ¬(R0Space TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic7 _ _ _ fact1530 fact1532 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(RegularSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1533 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(RegularSpace (sp47)) :=
  propLogic32 _ _ fact1534 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(RegularSpace (sp10)) :=
  propLogic46 _ _ _ fact1521 fact1535 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1530 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic2 _ _ _ fact1537 fact1532 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic107 _ _ fact1538 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic44 _ _ _ fact1521 fact1539 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : NormalSpace TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1530 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem fact1542 : CountablyCompactSpace TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.countablyCompactSpace

private theorem fact1543 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic4 _ _ fact1542 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : NormalSpace (sp47) :=
  propLogic80 _ _ _ fact1541 fact1543 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : NormalSpace (sp10) :=
  propLogic45 _ _ _ fact1521 fact1544 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailHalfDisc) :=
    TopologyByExample.OmegaOneTailHalfDisc.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic32 _ _ fact1546 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic44 _ _ _ fact1521 fact1547 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1546 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic13 _ _ fact1549 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic46 _ _ _ fact1521 fact1550 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : PreconnectedSpace (sp47) :=
  propLogic3 _ _ fact1524 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : PreconnectedSpace (sp10) :=
  propLogic43 _ _ _ fact1521 fact1552 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : LocallyPathConnectedSpace TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic4 _ _ fact1554 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : LocallyConnectedSpace TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1555 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : LocallyConnectedSpace (sp47) :=
  propLogic4 _ _ fact1556 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : LocallyConnectedSpace (sp10) :=
  propLogic45 _ _ _ fact1521 fact1557 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : LocallyPathConnectedSpace (sp47) :=
  propLogic18 _ _ fact1555 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : LocallyPathConnectedSpace (sp10) :=
  propLogic45 _ _ _ fact1521 fact1559
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic24 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact1562 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic0 _ _ fact1565 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic1 _ _ fact1527 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic0 _ _ fact1522 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp10)))

private theorem fact1570 : ¬(WeaklyLocallyCompactSpace (sp47)) :=
  propLogic107 _ _ fact1531 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem fact1571 : ¬(WeaklyLocallyCompactSpace (sp10)) :=
  propLogic46 _ _ _ fact1521 fact1570
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(DiscreteTopology (sp10)) :=
  propLogic0 _ _ fact1571 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic0 _ _ fact1536 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic0 _ _ fact1573 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1543 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic105 _ _ fact1575 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic43 _ _ _ fact1521 fact1576
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(CompactSpace (sp47)) :=
  propLogic32 _ _ fact1531 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(CompactSpace (sp10)) :=
  propLogic44 _ _ _ fact1521 fact1578 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic10 _ _ _ fact1542 fact1531 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(ParacompactSpace (sp47)) :=
  propLogic13 _ _ fact1580 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(ParacompactSpace (sp10)) :=
  propLogic46 _ _ _ fact1521 fact1581 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : PreconnectedSpace (sp51) :=
  propLogic43 _ _ _ fact873 fact896 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic45 _ _ _ fact873 fact895 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : TopologyByExample.ArcConnectedSpace TopologyByExample.Niemytzki :=
  propLogic49 _ _ _ fact870 fact895 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : TopologyByExample.ArcConnectedSpace (sp51) :=
  propLogic43 _ _ _ fact873 fact1585 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic24 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1587 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic47 _ _ fact873 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(T0Space (sp9)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(T1Space (sp9)) :=
  propLogic1 _ _ fact1590 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : LocallyPathConnectedSpace (sp9) :=
  propLogic45 _ _ _ fact1521 fact1559
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(T2Space (sp9)) :=
  propLogic10 _ _ _ fact1592 fact1593 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(T25Space (sp9)) :=
  propLogic1 _ _ fact1594 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic0 _ _ fact1595 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(RegularSpace (sp9)) :=
  propLogic46 _ _ _ fact1521 fact1535 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic44 _ _ _ fact1521 fact1539 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : NormalSpace (sp9) :=
  propLogic45 _ _ _ fact1521 fact1544 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic44 _ _ _ fact1521 fact1547 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic46 _ _ _ fact1521 fact1550 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : PreconnectedSpace (sp9) :=
  propLogic43 _ _ _ fact1521 fact1552 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic45 _ _ _ fact1521 fact1524 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : TopologyByExample.ArcConnectedSpace (sp9) :=
  propLogic43 _ _ _ fact1521 fact1604 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : LocallyConnectedSpace (sp9) :=
  propLogic45 _ _ _ fact1521 fact1557 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic24 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact1607 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic0 _ _ fact1610 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic1 _ _ fact1594 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic47 _ _ fact1521 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic0 _ _ fact1590 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp9)))

private theorem fact1615 : ¬(WeaklyLocallyCompactSpace (sp9)) :=
  propLogic46 _ _ _ fact1521 fact1570
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(DiscreteTopology (sp9)) :=
  propLogic0 _ _ fact1615 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic0 _ _ fact1597 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic0 _ _ fact1617 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic43 _ _ _ fact1521 fact1576
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(CompactSpace (sp9)) :=
  propLogic44 _ _ _ fact1521 fact1578 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(ParacompactSpace (sp9)) :=
  propLogic46 _ _ _ fact1521 fact1581 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(T0Space (sp70)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(T1Space (sp70)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(T2Space (sp70)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(T25Space (sp70)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : RegularSpace (sp70) :=
  propLogic137 _ _ _ Shared03.fact821 fact879 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : CompletelyRegularSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact180 fact878 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(NormalSpace (sp70)) :=
  propLogic93 _ _ _ fact888 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic93 _ _ _ fact890 («conditional_rule.sum-completely-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic93 _ _ _ fact893 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

private theorem condition1632 : Nonempty ℝ := by
  have h3533 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h3533

private theorem condition1633 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h3534 : Nonempty ℝ := condition1632
  let : Nonempty ℝ := h3534
  have h3535 : Nonempty (WithTopology Bool ⊤) := condition12
  let : Nonempty (WithTopology Bool ⊤) := h3535
  have h3532 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h3532

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(PreconnectedSpace (sp70)) :=
  have _h3536 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3537 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h3540 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3541 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1635 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : LocallyConnectedSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact209 fact951 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : LocallyPathConnectedSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact210 fact904 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : TopologyByExample.LocallyArcConnectedSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact205 fact903 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact1634 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

private theorem fact1641 : ¬(TopologyByExample.HasCountableDispersionSet (sp70)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact1641 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h3558 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3559 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(DiscreteTopology (sp70)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact190 fact920 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(CompactSpace (sp70)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(ParacompactSpace (sp70)) :=
  propLogic93 _ _ _ fact923 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : T0Space (sp64) :=
  propLogic178 _ _ fact874 fact874 («conditional_rule.sum-t0» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : T1Space (sp64) :=
  propLogic178 _ _ fact871 fact871 («conditional_rule.sum-t1» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : T2Space (sp64) :=
  propLogic178 _ _ fact870 fact870 («conditional_rule.sum-t2» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : T25Space (sp64) :=
  propLogic178 _ _ fact880 fact880 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : TopologyByExample.FunctionallyHausdorffSpace (sp64) :=
  propLogic178 _ _ fact882 fact882 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : RegularSpace (sp64) :=
  propLogic178 _ _ fact879 fact879 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : CompletelyRegularSpace (sp64) :=
  propLogic178 _ _ fact878 fact878 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(NormalSpace (sp64)) :=
  propLogic179 _ _ fact888 («conditional_rule.sum-normal» (X := (TopologyByExample.Niemytzki)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic179 _ _ fact890 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic179 _ _ fact893 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(PreconnectedSpace (sp64)) :=
  have _h3604 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h3605 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Niemytzki)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h3608 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h3609 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Niemytzki)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1666 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : LocallyConnectedSpace (sp64) :=
  propLogic178 _ _ fact951 fact951 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : LocallyPathConnectedSpace (sp64) :=
  propLogic178 _ _ fact904 fact904 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : TopologyByExample.LocallyArcConnectedSpace (sp64) :=
  propLogic178 _ _ fact903 fact903 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact1665 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic179 _ _ fact907 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic12 _ _ _ fact1656 fact1672 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h3626 : Nonempty TopologyByExample.Niemytzki := condition872
  have _h3627 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TotallyDisconnectedSpace TopologyByExample.Niemytzki) :=
  propLogic9 _ _ _ fact896 fact906 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic179 _ _ fact1675 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TotallySeparatedSpace TopologyByExample.Niemytzki) :=
  propLogic1 _ _ fact1675 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic179 _ _ fact1677 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(ZeroDimensionalSpace TopologyByExample.Niemytzki) :=
  propLogic9 _ _ _ fact951 fact893 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic179 _ _ fact1679 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.Niemytzki) :=
  propLogic11 _ _ _ fact895 fact1190 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic179 _ _ fact1681 («conditional_rule.sum-scattered» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(DiscreteTopology (sp64)) :=
  propLogic179 _ _ fact906 («conditional_rule.sum-discrete» (X := (TopologyByExample.Niemytzki)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic179 _ _ fact917 («conditional_rule.sum-metrizable» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Niemytzki) :=
  propLogic0 _ _ fact917 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic179 _ _ fact1685 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic178 _ _ fact920 fact920 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Niemytzki)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(CompactSpace (sp64)) :=
  propLogic179 _ _ fact978 («conditional_rule.sum-compact» (X := (TopologyByExample.Niemytzki)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(ParacompactSpace (sp64)) :=
  propLogic179 _ _ fact923 («conditional_rule.sum-paracompact» (X := (TopologyByExample.Niemytzki))
    (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(T0Space (sp49)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(T1Space (sp49)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(T2Space (sp49)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(T25Space (sp49)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(RegularSpace (sp49)) :=
  propLogic93 _ _ _ fact1534 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic93 _ _ _ fact1538 («conditional_rule.sum-completely-regular» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : NormalSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact220 fact1541 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic93 _ _ _ fact1546 («conditional_rule.sum-completely-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic93 _ _ _ fact1549 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem condition1700 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := by
  have h3681 : Nonempty TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.nonempty
  exact h3681

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(PreconnectedSpace (sp49)) :=
  have _h3680 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3682 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h3685 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3686 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1702 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : LocallyConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact209 fact1556 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : LocallyPathConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact210 fact1555 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : TopologyByExample.LocallyArcConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact205 fact1554 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1701 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

private theorem fact1708 : ¬(TopologyByExample.HasCountableDispersionSet (sp49)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1708 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h3703 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3704 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(DiscreteTopology (sp49)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic137 _ _ _ Shared01.fact190 fact1575 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(CompactSpace (sp49)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(ParacompactSpace (sp49)) :=
  propLogic93 _ _ _ fact1580 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤))
    (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : T0Space TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : T0Space (sp26) :=
  propLogic178 _ _ fact1722 fact1722 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem fact1724 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic7 _ _ _ fact1530 fact1531 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(T1Space TopologyByExample.OmegaOneTailHalfDisc) :=
  have _h3734 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic1 _ _ fact1724 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(T1Space (sp26)) :=
  propLogic179 _ _ fact1725 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(T2Space TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1725 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(T2Space (sp26)) :=
  propLogic179 _ _ fact1727 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(T25Space TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1727 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(T25Space (sp26)) :=
  propLogic179 _ _ fact1729 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
    TopologyByExample.OmegaOneTailHalfDisc.not_biconnectedSpace

private theorem fact1732 : ¬(Subsingleton TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1731 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic12 _ _ _ fact1537 fact1732 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic179 _ _ fact1733 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(RegularSpace (sp26)) :=
  propLogic179 _ _ fact1534 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic179 _ _ fact1538 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : NormalSpace (sp26) :=
  propLogic178 _ _ fact1541 fact1541 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic179 _ _ fact1546 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic179 _ _ fact1549 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(PreconnectedSpace (sp26)) :=
  have _h3762 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  have _h3763 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  have _h3766 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  have _h3767 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic0 _ _ fact1741 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : LocallyConnectedSpace (sp26) :=
  propLogic178 _ _ fact1556 fact1556 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : LocallyPathConnectedSpace (sp26) :=
  propLogic178 _ _ fact1555 fact1555 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : TopologyByExample.LocallyArcConnectedSpace (sp26) :=
  propLogic178 _ _ fact1554 fact1554 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic0 _ _ fact1740 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic8 _ _ _ fact1743 fact1741 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  have _h3782 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  have _h3783 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1530 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic48 _ _ _ fact1749 fact1732 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic179 _ _ fact1750 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1725 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic179 _ _ fact1752 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1733 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic179 _ _ fact1754 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1538 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic179 _ _ fact1756 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic11 _ _ _ fact1758 fact1732 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic179 _ _ fact1759 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem fact1761 : ¬(TopologyByExample.FullyT4Space
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic27 _ _ _ fact1542 fact1531 (fun _ _ ↦
    «conditional_rule.countably-compact-fully-t4-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic0 _ _ fact1761 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(DiscreteTopology (sp26)) :=
  propLogic179 _ _ fact1762 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic0 _ _ fact1549 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic179 _ _ fact1764 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic0 _ _ fact1764 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic179 _ _ fact1766 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic178 _ _ fact1575 fact1575 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(CompactSpace (sp26)) :=
  propLogic179 _ _ fact1531 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(ParacompactSpace (sp26)) :=
  propLogic179 _ _ fact1580 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(T0Space (sp55)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(T1Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(T2Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(T25Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

private theorem fact1776 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(CompactSpace TopologyByExample.OmegaOneTailCircle) :=
    TopologyByExample.OmegaOneTailCircle.not_compactSpace

private theorem fact1778 : ¬(IndiscreteTopology TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1777 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

private theorem fact1779 : ¬(R0Space TopologyByExample.OmegaOneTailCircle) :=
  propLogic7 _ _ _ fact1776 fact1778 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(RegularSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1779 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(RegularSpace (sp55)) :=
  propLogic93 _ _ _ fact1780 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailCircle :=
  propLogic3 _ _ fact1776 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(CompletelyRegularSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic2 _ _ _ fact1782 fact1778 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic93 _ _ _ fact1783 («conditional_rule.sum-completely-regular» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : CompletelyNormalSpace TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : NormalSpace TopologyByExample.OmegaOneTailCircle :=
  propLogic4 _ _ fact1785 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : NormalSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact220 fact1786 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : CompletelyNormalSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact179 fact1785 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(PerfectlyNormalSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic0 _ _ fact1779 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic93 _ _ _ fact1789 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

private theorem condition1791 : Nonempty TopologyByExample.OmegaOneTailCircle := by
  have h3863 : Nonempty TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.nonempty
  exact h3863

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(PreconnectedSpace (sp55)) :=
  have _h3862 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3864 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h3867 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3868 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1793 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : LocallyPathConnectedSpace TopologyByExample.OmegaOneTailCircle :=
  propLogic4 _ _ fact1795 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : LocallyConnectedSpace TopologyByExample.OmegaOneTailCircle :=
  propLogic3 _ _ fact1796 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : LocallyConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact209 fact1797 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : LocallyPathConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact210 fact1796 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : TopologyByExample.LocallyArcConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact205 fact1795 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1792 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

private theorem fact1802 : ¬(TopologyByExample.HasCountableDispersionSet (sp55)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1802 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h3889 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1633
  have _h3890 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(DiscreteTopology (sp55)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

private theorem fact1813 : CountablyCompactSpace TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.countablyCompactSpace

private theorem fact1814 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailCircle :=
  propLogic4 _ _ fact1813 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailCircle :=
  propLogic3 _ _ fact1814 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact190 fact1815 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(CompactSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic10 _ _ _ fact1813 fact1777 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(ParacompactSpace (sp55)) :=
  propLogic93 _ _ _ fact1818 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤))
    (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : T0Space TopologyByExample.OmegaOneTailCircle :=
    TopologyByExample.OmegaOneTailCircle.t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : T0Space (sp34) :=
  propLogic178 _ _ fact1820 fact1820 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

private theorem fact1822 : ¬(TopologyByExample.HasClosedPoint
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic7 _ _ _ fact1776 fact1777 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(T1Space TopologyByExample.OmegaOneTailCircle) :=
  have _h3926 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic1 _ _ fact1822 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(T1Space (sp34)) :=
  propLogic179 _ _ fact1823 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(T2Space TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1823 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(T2Space (sp34)) :=
  propLogic179 _ _ fact1825 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(T25Space TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1825 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(T25Space (sp34)) :=
  propLogic179 _ _ fact1827 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailCircle) :=
    TopologyByExample.OmegaOneTailCircle.not_biconnectedSpace

private theorem fact1830 : ¬(Subsingleton TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1829 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic12 _ _ _ fact1782 fact1830 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic179 _ _ fact1831 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(RegularSpace (sp34)) :=
  propLogic179 _ _ fact1780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic179 _ _ fact1783 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : NormalSpace (sp34) :=
  propLogic178 _ _ fact1786 fact1786 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : CompletelyNormalSpace (sp34) :=
  propLogic178 _ _ fact1785 fact1785 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic179 _ _ fact1789 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(PreconnectedSpace (sp34)) :=
  have _h3954 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h3955 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOneTailCircle))
    (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h3958 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h3959 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact1839 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : LocallyConnectedSpace (sp34) :=
  propLogic178 _ _ fact1797 fact1797 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : LocallyPathConnectedSpace (sp34) :=
  propLogic178 _ _ fact1796 fact1796 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : TopologyByExample.LocallyArcConnectedSpace (sp34) :=
  propLogic178 _ _ fact1795 fact1795 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact1838 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic8 _ _ _ fact1841 fact1839 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h3974 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h3975 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailCircle :=
  propLogic3 _ _ fact1776 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic48 _ _ _ fact1847 fact1830 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic179 _ _ fact1848 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(TotallyDisconnectedSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1823 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic179 _ _ fact1850 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TotallySeparatedSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1831 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic179 _ _ fact1852 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(ZeroDimensionalSpace TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1783 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic179 _ _ fact1854 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailCircle := TopologyByExample.OmegaOneTailCircle.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic11 _ _ _ fact1856 fact1830 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic179 _ _ fact1857 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

private theorem fact1859 : ¬(TopologyByExample.FullyT4Space TopologyByExample.OmegaOneTailCircle) :=
  propLogic27 _ _ _ fact1813 fact1777 (fun _ _ ↦
    «conditional_rule.countably-compact-fully-t4-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailCircle) :=
  propLogic0 _ _ fact1859 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(DiscreteTopology (sp34)) :=
  propLogic179 _ _ fact1860 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic0 _ _ fact1818 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic179 _ _ fact1862 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic0 _ _ fact1862 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic179 _ _ fact1864 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic178 _ _ fact1815 fact1815 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(CompactSpace (sp34)) :=
  propLogic179 _ _ fact1777 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(ParacompactSpace (sp34)) :=
  propLogic179 _ _ fact1818 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(T0Space (sp71)) :=
  have _h4020 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4021 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(T1Space (sp71)) :=
  have _h4024 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4025 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(T2Space (sp71)) :=
  have _h4028 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4029 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(T25Space (sp71)) :=
  have _h4032 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4033 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  have _h4036 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4037 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : RegularSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact1149 fact879 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : CompletelyRegularSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact1136 fact878 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(NormalSpace (sp71)) :=
  have _h4044 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact888 («conditional_rule.product-normal-second-factor» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(CompletelyNormalSpace (sp71)) :=
  have _h4047 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact890 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(PerfectlyNormalSpace (sp71)) :=
  have _h4050 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact893 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : PreconnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared00.fact439 fact896 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : TopologyByExample.PathPreconnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared00.fact452 fact895 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : TopologyByExample.ArcConnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact871 fact1585 (fun _ _ ↦ «conditional_rule.product-arc-connected»
    (X := (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : LocallyConnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact1143 fact951 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : LocallyPathConnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact874 fact904 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : TopologyByExample.LocallyArcConnectedSpace (sp71) :=
  propLogic49 _ _ _ Shared02.fact873 fact903 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

private theorem fact1885 : ¬(Subsingleton TopologyByExample.Niemytzki) :=
  propLogic1 _ _ fact906 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic194 _ _ _ Shared02.fact876 fact1885
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact1886 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h4071 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4072 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic93 _ _ _ fact1190 («conditional_rule.product-strongly-connected» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  have _h4075 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4076 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TotallyDisconnectedSpace (sp71)) :=
  have _h4079 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4080 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TotallySeparatedSpace (sp71)) :=
  have _h4083 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4084 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(ZeroDimensionalSpace (sp71)) :=
  have _h4087 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4088 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic93 _ _ _ fact1679 («conditional_rule.product-zero-dimensional» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  have _h4091 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4092 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(DiscreteTopology (sp71)) :=
  have _h4095 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic28 _ _ Shared02.fact877 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  have _h4098 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4099 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  have _h4102 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4103 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic68 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic95 _ _ _ _ _ Shared00.fact428 fact920
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(CompactSpace (sp71)) :=
  have _h4108 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  have _h4109 : Nonempty TopologyByExample.Niemytzki := condition872
  propLogic93 _ _ _ fact978 («conditional_rule.product-compact» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(ParacompactSpace (sp71)) :=
  have _h4112 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact923 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    (ℝ) ⊤)) (Y := (TopologyByExample.Niemytzki)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : T0Space (sp47) :=
  propLogic105 _ _ fact1722 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(T1Space (sp47)) :=
  propLogic107 _ _ fact1725 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(T2Space (sp47)) :=
  propLogic32 _ _ fact1727 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(T25Space (sp47)) :=
  propLogic107 _ _ fact1729 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic107 _ _ fact1733 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : TopologyByExample.LocallyArcConnectedSpace (sp47) :=
  propLogic18 _ _ fact1554 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  have _h4127 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact1906 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h4132 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic1 _ _ fact1901 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic1 _ _ fact1901 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact1902 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(ZeroDimensionalSpace (sp47)) :=
  have _h4141 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  have _h4144 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic32 _ _ fact1764 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact1914 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic32 _ _ fact1766 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : T0Space (sp44) :=
  propLogic5 _ _ _ Shared02.fact538 fact771 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(T1Space (sp44)) :=
  have _h4155 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4156 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(T2Space (sp44)) :=
  have _h4159 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4160 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(T25Space (sp44)) :=
  have _h4163 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4164 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  have _h4167 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4168 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(RegularSpace (sp44)) :=
  have _h4171 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4172 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(CompletelyRegularSpace (sp44)) :=
  have _h4175 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4176 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

private theorem fact1924 : TopologyByExample.UltraconnectedSpace (sp44) :=
  propLogic5 _ _ _ Shared02.fact528 fact773 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : NormalSpace (sp44) :=
  propLogic3 _ _ fact1924 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(CompletelyNormalSpace (sp44)) :=
  have _h4183 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(PerfectlyNormalSpace (sp44)) :=
  have _h4186 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : PreconnectedSpace TopologyByExample.OmegaOneTailComb :=
  propLogic3 _ _ fact812 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : PreconnectedSpace (sp44) :=
  propLogic5 _ _ _ Shared02.fact530 fact1928 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic5 _ _ _ Shared02.fact529 fact812 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic130 _ _ _ _ Shared02.fact528 fact821 fact813
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(LocallyConnectedSpace (sp44)) :=
  have _h4197 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4198 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(LocallyPathConnectedSpace (sp44)) :=
  have _h4201 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4202 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1933 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic167 _ _ _ Shared02.fact517 fact785
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1935 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : TopologyByExample.StronglyConnectedSpace (sp44) :=
  propLogic5 _ _ _ Shared02.fact536 fact783 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  have _h4213 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4214 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TotallyDisconnectedSpace (sp44)) :=
  have _h4217 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4218 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TotallySeparatedSpace (sp44)) :=
  have _h4221 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4222 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(ZeroDimensionalSpace (sp44)) :=
  have _h4225 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4226 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  have _h4229 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4230 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(DiscreteTopology (sp44)) :=
  have _h4233 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  have _h4236 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4237 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  have _h4240 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4241 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic100 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic99 _ _ _ _ _ Shared02.fact522 fact833
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ¬(CompactSpace (sp44)) :=
  have _h4246 : Nonempty TopologyByExample.IntegerBroom := condition107
  have _h4247 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic97 _ _ _ fact774 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(ParacompactSpace (sp44)) :=
  have _h4250 : Nonempty TopologyByExample.IntegerBroom := condition107
  propLogic28 _ _ fact827 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(T0Space (sp67)) :=
  have _h4253 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4254 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(T1Space (sp67)) :=
  have _h4257 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4258 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(T2Space (sp67)) :=
  have _h4261 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4262 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(T25Space (sp67)) :=
  have _h4265 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4266 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  have _h4269 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4270 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(RegularSpace (sp67)) :=
  have _h4273 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4274 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact790 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(CompletelyRegularSpace (sp67)) :=
  have _h4277 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4278 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact792 («conditional_rule.product-completely-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : NormalSpace (sp67) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact689 Shared03.fact704 Shared03.fact825 fact795
    fact832 («conditional_rule.product-normal-compact-regular-second-countable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : CompletelyNormalSpace (sp67) :=
  have _h4283 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic43 _ _ _ Shared03.fact596 fact794
    («conditional_rule.product-indiscrete-left-completely-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(PerfectlyNormalSpace (sp67)) :=
  have _h4286 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic28 _ _ fact798 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : PreconnectedSpace (sp67) :=
  propLogic49 _ _ _ Shared03.fact615 fact1928 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : TopologyByExample.PathPreconnectedSpace (sp67) :=
  propLogic49 _ _ _ Shared03.fact634 fact812 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : TopologyByExample.ArcConnectedSpace (sp67) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact821 fact813
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(LocallyConnectedSpace (sp67)) :=
  have _h4295 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4296 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact803 («conditional_rule.product-locally-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(LocallyPathConnectedSpace (sp67)) :=
  have _h4299 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4300 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact805 («conditional_rule.product-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1963 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic194 _ _ _ Shared03.fact597 fact785
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact1965 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic49 _ _ _ Shared03.fact624 fact783 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  have _h4311 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4312 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h4315 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4316 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h4319 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4320 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h4323 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4324 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact819 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  have _h4327 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4328 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(DiscreteTopology (sp67)) :=
  have _h4331 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  have _h4334 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4335 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  have _h4338 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4339 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 fact833
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(CompactSpace (sp67)) :=
  have _h4344 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4345 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic93 _ _ _ fact774 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(ParacompactSpace (sp67)) :=
  have _h4348 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic28 _ _ fact827 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailComb) :=
  propLogic1 _ _ fact784 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : PreconnectedSpace TopologyByExample.OmegaOneTailKirch :=
  propLogic3 _ _ fact197 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailKirch) :=
  propLogic1 _ _ fact204 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic3 _ _ fact1053 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : PreconnectedSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete :=
  propLogic3 _ _ fact1982 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
    TopologyByExample.OmegaOneTailBernsteinIndiscrete.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact1055 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : PreconnectedSpace TopologyByExample.OmegaOneTailBernstein :=
  propLogic3 _ _ fact1115 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailBernstein) :=
  propLogic1 _ _ fact1122 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : T0Space (sp35) :=
  propLogic5 _ _ _ fact189 Shared01.fact755 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

private theorem condition1989 : Nonempty TopologyByExample.OverlappingInterval := by
  have h4370 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h4370

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(T1Space (sp35)) :=
  have _h4369 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4371 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact195 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(T2Space (sp35)) :=
  have _h4374 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4375 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact199 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(T25Space (sp35)) :=
  have _h4378 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4379 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact201 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  have _h4382 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4383 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact206 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(RegularSpace (sp35)) :=
  have _h4386 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4387 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact210 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(CompletelyRegularSpace (sp35)) :=
  have _h4390 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4391 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact212 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(NormalSpace (sp35)) :=
  have _h4394 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  propLogic28 _ _ Shared01.fact761 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(CompletelyNormalSpace (sp35)) :=
  have _h4397 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact216 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(PerfectlyNormalSpace (sp35)) :=
  have _h4400 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact218 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : PreconnectedSpace (sp35) :=
  propLogic5 _ _ _ fact1980 Shared01.fact747 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailKirch)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : TopologyByExample.PathPreconnectedSpace (sp35) :=
  propLogic5 _ _ _ fact197 Shared01.fact746 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.OmegaOneTailKirch))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : TopologyByExample.ArcConnectedSpace (sp35) :=
  propLogic130 _ _ _ _ fact191 Shared01.fact729 Shared01.fact767
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : LocallyConnectedSpace (sp35) :=
  propLogic5 _ _ _ fact224 Shared01.fact759 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(LocallyPathConnectedSpace (sp35)) :=
  have _h4411 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4412 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact226 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact2003 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic167 _ _ _ fact205 Shared01.fact753
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact2005 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : TopologyByExample.StronglyConnectedSpace (sp35) :=
  propLogic5 _ _ _ fact203 Shared01.fact752 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  have _h4423 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4424 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact233 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(TotallyDisconnectedSpace (sp35)) :=
  have _h4427 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4428 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact237 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TotallySeparatedSpace (sp35)) :=
  have _h4431 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4432 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact239 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(ZeroDimensionalSpace (sp35)) :=
  have _h4435 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4436 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact241 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  have _h4439 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4440 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact235 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(DiscreteTopology (sp35)) :=
  have _h4443 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact236 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  have _h4446 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4447 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact245 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  have _h4450 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4451 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact247 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic172 _ _ _ _ _ fact1041 Shared01.fact736
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(CompactSpace (sp35)) :=
  have _h4456 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4457 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact192 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(ParacompactSpace (sp35)) :=
  have _h4460 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact252 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(T0Space (sp66)) :=
  have _h4463 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4464 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(T1Space (sp66)) :=
  have _h4467 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4468 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(T2Space (sp66)) :=
  have _h4471 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4472 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(T25Space (sp66)) :=
  have _h4475 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4476 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  have _h4479 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4480 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(RegularSpace (sp66)) :=
  have _h4483 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4484 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact210 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(CompletelyRegularSpace (sp66)) :=
  have _h4487 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4488 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact212 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : NormalSpace (sp66) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact214 fact1040 Shared00.fact428 Shared02.fact1149
    Shared00.fact454 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(CompletelyNormalSpace (sp66)) :=
  have _h4493 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact216 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(PerfectlyNormalSpace (sp66)) :=
  have _h4496 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact218 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : PreconnectedSpace (sp66) :=
  propLogic5 _ _ _ fact1980 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailKirch)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : TopologyByExample.PathPreconnectedSpace (sp66) :=
  propLogic5 _ _ _ fact197 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.OmegaOneTailKirch))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : TopologyByExample.ArcConnectedSpace (sp66) :=
  propLogic130 _ _ _ _ fact191 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : LocallyConnectedSpace (sp66) :=
  propLogic5 _ _ _ fact224 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(LocallyPathConnectedSpace (sp66)) :=
  have _h4507 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4508 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact226 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact2033 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic167 _ _ _ fact205 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact2035 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : TopologyByExample.StronglyConnectedSpace (sp66) :=
  propLogic5 _ _ _ fact203 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  have _h4519 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4520 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(TotallyDisconnectedSpace (sp66)) :=
  have _h4523 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4524 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(TotallySeparatedSpace (sp66)) :=
  have _h4527 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4528 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(ZeroDimensionalSpace (sp66)) :=
  have _h4531 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4532 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact241 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  have _h4535 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4536 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(DiscreteTopology (sp66)) :=
  have _h4539 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact236 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  have _h4542 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4543 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  have _h4546 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4547 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic172 _ _ _ _ _ fact1041 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(CompactSpace (sp66)) :=
  have _h4552 : Nonempty TopologyByExample.OmegaOneTailKirch := condition194
  have _h4553 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact192 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(ParacompactSpace (sp66)) :=
  have _h4556 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact252 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailKirch)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(T0Space (sp58)) :=
  have _h4559 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4560 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(T1Space (sp58)) :=
  have _h4563 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4564 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(T2Space (sp58)) :=
  have _h4567 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4568 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(T25Space (sp58)) :=
  have _h4571 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4572 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h4575 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4576 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(RegularSpace (sp58)) :=
  have _h4579 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4580 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact1128 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h4583 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4584 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact1130 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : NormalSpace (sp58) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact1133 fact1168 Shared00.fact428 Shared02.fact1149
    Shared00.fact454 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : CompletelyNormalSpace (sp58) :=
  have _h4589 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic43 _ _ _ Shared02.fact875 fact1132
    («conditional_rule.product-indiscrete-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h4592 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact1136 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : PreconnectedSpace (sp58) :=
  propLogic5 _ _ _ fact1986 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailBernstein))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic5 _ _ _ fact1115 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : TopologyByExample.ArcConnectedSpace (sp58) :=
  propLogic130 _ _ _ _ fact1109 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : LocallyConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact1141 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(LocallyPathConnectedSpace (sp58)) :=
  have _h4603 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4604 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact1143 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact2063 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic167 _ _ _ fact1123 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact2065 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : TopologyByExample.StronglyConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact1121 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h4615 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4616 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h4619 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4620 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h4623 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4624 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h4627 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4628 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact1158 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  have _h4631 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4632 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(DiscreteTopology (sp58)) :=
  have _h4635 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact1153 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h4638 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4639 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h4642 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4643 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic172 _ _ _ _ _ fact1169 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(CompactSpace (sp58)) :=
  have _h4648 : Nonempty TopologyByExample.OmegaOneTailBernstein := condition1112
  have _h4649 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic100 _ _ _ fact1110 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(ParacompactSpace (sp58)) :=
  have _h4652 : Nonempty (WithTopology (ℝ) ⊤) := condition645
  propLogic28 _ _ fact1163 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailBernstein)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(T0Space (sp30)) :=
  propLogic23 _ _ Shared01.fact622 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem condition2080 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := by
  have h4657 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete :=
    TopologyByExample.OmegaOneTailKirchIndiscrete.nonempty
  exact h4657

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(T1Space (sp30)) :=
  have _h4658 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(T2Space (sp30)) :=
  have _h4661 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(T25Space (sp30)) :=
  propLogic1 _ _ fact2082 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic0 _ _ fact2083 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(RegularSpace (sp30)) :=
  have _h4668 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic0 _ _ fact2085 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp30)))

private theorem fact2087 : TopologyByExample.UltraconnectedSpace (sp30) :=
  propLogic26 _ _ Shared01.fact611 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : NormalSpace (sp30) :=
  propLogic3 _ _ fact2087 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp30)))

private theorem fact2089 : PreirreducibleSpace (sp30) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact2090 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) :=
  propLogic1 _ _ Shared01.fact608 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact2091 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp30)) :=
  propLogic23 _ _ fact2090 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic2 _ _ _ fact2089 fact2091 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(PerfectlyNormalSpace (sp30)) :=
  have _h4685 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : PreconnectedSpace (sp30) :=
  propLogic3 _ _ fact2094 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  have _h4692 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : LocallyPathConnectedSpace (sp30) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : LocallyConnectedSpace (sp30) :=
  propLogic3 _ _ fact2097 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  have _h4699 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic223 _ _ _ Shared01.fact613 Shared01.fact606
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic62 _ _ Shared01.fact625 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : TopologyByExample.StronglyConnectedSpace (sp30) :=
  propLogic4 _ _ fact2089 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic1 _ _ fact2081 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TotallyDisconnectedSpace (sp30)) :=
  have _h4710 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TotallySeparatedSpace (sp30)) :=
  have _h4713 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(ZeroDimensionalSpace (sp30)) :=
  have _h4716 : Nonempty TopologyByExample.OmegaOneTailKirchIndiscrete := condition2080
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic23 _ _ Shared01.fact623 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(DiscreteTopology (sp30)) :=
  propLogic0 _ _ fact2106 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic0 _ _ fact2082 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic0 _ _ fact2109 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp30)))

private theorem fact2111 : CountablyCompactSpace (sp30) :=
  propLogic26 _ _ Shared01.fact614 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact2112 : TopologyByExample.CountablyParacompactSpace (sp30) :=
  propLogic4 _ _ fact2111 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic3 _ _ fact2112 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(CompactSpace (sp30)) :=
  propLogic23 _ _ Shared01.fact607 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(ParacompactSpace (sp30)) :=
  propLogic10 _ _ _ fact2111 fact2114 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : T0Space (sp46) :=
  propLogic26 _ _ fact771 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(T1Space (sp46)) :=
  have _h4739 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(T2Space (sp46)) :=
  have _h4742 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(T25Space (sp46)) :=
  propLogic1 _ _ fact2118 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic0 _ _ fact2119 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(RegularSpace (sp46)) :=
  have _h4749 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic0 _ _ fact2121 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp46)))

private theorem fact2123 : TopologyByExample.UltraconnectedSpace (sp46) :=
  propLogic26 _ _ fact773 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : NormalSpace (sp46) :=
  propLogic3 _ _ fact2123 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp46)))

private theorem fact2125 : PreirreducibleSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

private theorem fact2126 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OmegaOneTailComb) :=
  propLogic0 _ _ fact805 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

private theorem fact2127 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp46)) :=
  propLogic23 _ _ fact2126 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic2 _ _ _ fact2125 fact2127 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(PerfectlyNormalSpace (sp46)) :=
  have _h4766 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : TopologyByExample.PathPreconnectedSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : PreconnectedSpace (sp46) :=
  propLogic3 _ _ fact2130 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  have _h4773 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : LocallyPathConnectedSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : LocallyConnectedSpace (sp46) :=
  propLogic3 _ _ fact2133 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  have _h4780 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic223 _ _ _ fact1928 fact784 («conditional_rule.closed-extension-biconnected-reflection»
    (X := (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic62 _ _ fact815 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : TopologyByExample.StronglyConnectedSpace (sp46) :=
  propLogic4 _ _ fact2125 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic1 _ _ fact2117 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TotallyDisconnectedSpace (sp46)) :=
  have _h4791 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TotallySeparatedSpace (sp46)) :=
  have _h4794 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(ZeroDimensionalSpace (sp46)) :=
  have _h4797 : Nonempty TopologyByExample.OmegaOneTailComb := condition776
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic23 _ _ fact822 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact2142 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2118 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2145 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

private theorem fact2147 : CountablyCompactSpace (sp46) :=
  propLogic26 _ _ fact826 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

private theorem fact2148 : TopologyByExample.CountablyParacompactSpace (sp46) :=
  propLogic4 _ _ fact2147 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic3 _ _ fact2148 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(CompactSpace (sp46)) :=
  propLogic23 _ _ fact774 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(ParacompactSpace (sp46)) :=
  propLogic10 _ _ _ fact2147 fact2150 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic3 _ _ fact1369 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : PreconnectedSpace TopologyByExample.OmegaOneTailIndiscretePair :=
  propLogic3 _ _ fact2152 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailIndiscretePair) :=
  propLogic1 _ _ fact1371 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscretePair)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : PreconnectedSpace TopologyByExample.OmegaOneTailCirclePlusPoint :=
  propLogic3 _ _ fact1432 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailCirclePlusPoint) :=
  propLogic1 _ _ fact1439 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact1310 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : PreconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
  propLogic3 _ _ fact2157 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop :=
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1312 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(T0Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.not_t0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(T1Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2161 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(T2Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic10 _ _ _ fact2163 fact2164 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(T25Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2165 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

private theorem fact2167 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic3 _ _ fact2167 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.not_biconnectedSpace

private theorem fact2170 : ¬(Subsingleton TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2169 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic12 _ _ _ fact2168 fact2170 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(RegularSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2172 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : CompletelyNormalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : NormalSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic4 _ _ fact2174 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

private theorem fact2176 : ¬(R0Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic27 _ _ _ fact2175 fact2173 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2176 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic3 _ _ fact2167 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : PreconnectedSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic3 _ _ fact2178 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : LocallyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic3 _ _ fact2163 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2169 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2162 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2162 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2165 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic1 _ _ fact2173 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2161 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(DiscreteTopology TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2164 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2172 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic0 _ _ fact2189 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

private theorem fact2191 : CountablyCompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.countablyCompactSpace

private theorem fact2192 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic4 _ _ fact2191 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle :=
  propLogic3 _ _ fact2192 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(CompactSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(ParacompactSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle) :=
  propLogic10 _ _ _ fact2191 fact2194 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailIndiscreteLoopCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : T0Space (sp31) :=
  propLogic5 _ _ _ fact1820 Shared01.fact755 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(T1Space (sp31)) :=
  have _h4886 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4887 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1823 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T2Space (sp31)) :=
  have _h4890 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4891 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1825 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T25Space (sp31)) :=
  have _h4894 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4895 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1827 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  have _h4898 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4899 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1831 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(RegularSpace (sp31)) :=
  have _h4902 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4903 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1780 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(CompletelyRegularSpace (sp31)) :=
  have _h4906 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4907 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1783 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(NormalSpace (sp31)) :=
  have _h4910 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic28 _ _ Shared01.fact761 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(CompletelyNormalSpace (sp31)) :=
  have _h4913 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  propLogic28 _ _ Shared01.fact744 («conditional_rule.product-completely-normal-second-factor» (X
    := (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(PerfectlyNormalSpace (sp31)) :=
  have _h4916 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact1789 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : PreconnectedSpace TopologyByExample.OmegaOneTailCircle :=
  propLogic3 _ _ fact1847 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : PreconnectedSpace (sp31) :=
  propLogic5 _ _ _ fact2206 Shared01.fact747 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailCircle)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1847 Shared01.fact746 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.OmegaOneTailCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : TopologyByExample.ArcConnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1856 Shared01.fact729 (fun _ _ ↦ «conditional_rule.product-arc-connected» (X
    := (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : LocallyConnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1797 Shared01.fact759 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : LocallyPathConnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1796 Shared01.fact760 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : TopologyByExample.LocallyArcConnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1795 Shared01.fact730 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.OmegaOneTailCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic167 _ _ _ fact1830 Shared01.fact753
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact2213 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic5 _ _ _ fact1782 Shared01.fact752 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  have _h4939 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4940 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1848 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TotallyDisconnectedSpace (sp31)) :=
  have _h4943 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4944 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1850 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TotallySeparatedSpace (sp31)) :=
  have _h4947 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4948 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1852 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(ZeroDimensionalSpace (sp31)) :=
  have _h4951 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4952 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1854 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  have _h4955 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4956 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1857 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(DiscreteTopology (sp31)) :=
  have _h4959 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact1860 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  have _h4962 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4963 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1862 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  have _h4966 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4967 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1864 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic172 _ _ _ _ _ fact1815 Shared01.fact736
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(CompactSpace (sp31)) :=
  have _h4972 : Nonempty TopologyByExample.OmegaOneTailCircle := condition1791
  have _h4973 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic100 _ _ _ fact1777 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(ParacompactSpace (sp31)) :=
  have _h4976 : Nonempty TopologyByExample.OverlappingInterval := condition1989
  propLogic28 _ _ fact1818 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(T0Space (sp59)) :=
  have _h4979 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4980 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(T1Space (sp59)) :=
  have _h4983 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4984 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(T2Space (sp59)) :=
  have _h4987 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4988 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(T25Space (sp59)) :=
  have _h4991 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4992 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h4995 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h4996 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(RegularSpace (sp59)) :=
  have _h4999 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5000 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic93 _ _ _ fact1534 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(CompletelyRegularSpace (sp59)) :=
  have _h5003 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5004 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic93 _ _ _ fact1538 («conditional_rule.product-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : NormalSpace (sp59) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact689 Shared03.fact704 Shared03.fact825 fact1541
    fact1543 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(CompletelyNormalSpace (sp59)) :=
  have _h5009 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic28 _ _ fact1546 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h5012 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic28 _ _ fact1549 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : PreconnectedSpace TopologyByExample.OmegaOneTailHalfDisc :=
  propLogic3 _ _ fact1749 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : PreconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared03.fact615 fact2237 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared03.fact634 fact1749 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact1758 fact1750
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : LocallyConnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared03.fact631 fact1556 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : LocallyPathConnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared03.fact630 fact1555 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

private theorem condition2243 : Nontrivial TopologyByExample.OmegaOneTailHalfDisc := by
  have h5027 : Nontrivial TopologyByExample.OmegaOneTailHalfDisc :=
    TopologyByExample.OmegaOneTailHalfDisc.nontrivial
  exact h5027

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : TopologyByExample.LocallyArcConnectedSpace (sp59) :=
  have _h5028 : Nontrivial TopologyByExample.OmegaOneTailHalfDisc := condition2243
  propLogic131 _ _ _ _ fact1758 fact1554 Shared03.fact596
    («conditional_rule.product-indiscrete-locally-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic194 _ _ _ Shared03.fact597 fact1732
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact2245 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : TopologyByExample.StronglyConnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared03.fact624 fact1537 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h5037 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5038 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h5041 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5042 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h5045 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5046 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h5049 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5050 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic93 _ _ _ fact1756 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h5053 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5054 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(DiscreteTopology (sp59)) :=
  have _h5057 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h5060 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5061 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h5064 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5065 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 fact1575
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(CompactSpace (sp59)) :=
  have _h5070 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5071 : Nonempty TopologyByExample.OmegaOneTailHalfDisc := condition1700
  propLogic93 _ _ _ fact1531 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(ParacompactSpace (sp59)) :=
  have _h5074 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic28 _ _ fact1580 («conditional_rule.product-paracompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailHalfDisc) :=
  propLogic1 _ _ fact1731 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailHalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailCircle) :=
  propLogic1 _ _ fact1829 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOneTailCircle)))

private theorem fact2261 : T0Space (ℕ → (TopologyByExample.OmegaOne)) :=
  propLogic14 _ _ Shared03.fact1152 («conditional_rule.countable-power-t0» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : T0Space (sp50) :=
  propLogic26 _ _ fact2261 («conditional_rule.closed-extension-t0» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : PreconnectedSpace (sp50) :=
  propLogic3 _ _ fact2263 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp50)))

private theorem fact2265 : TopologyByExample.HasIsolatedPoint (sp50) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2266 : Nontrivial TopologyByExample.OmegaOne := by
  have h5094 : Nontrivial TopologyByExample.OmegaOne := inferInstance
  exact h5094

private theorem fact2267 : ¬(TopologyByExample.AbelianHomeomorphismGroup (ℕ →
    (TopologyByExample.OmegaOne))) :=
  have _h5095 : Nontrivial TopologyByExample.OmegaOne := condition2266
  propLogic248 _ _ _ _ («conditional_rule.countable-power-homeo-obstructions» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2268 : ¬(TopologyByExample.AbelianHomeomorphismGroup (sp50)) :=
  propLogic23 _ _ fact2267 («conditional_rule.closed-extension-abelian-homeo» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(Subsingleton (sp50)) :=
  propLogic1 _ _ fact2268 (fun _ ↦
    «conditional_rule.subsingleton-implies-abelian-homeomorphism-group» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(T1Space (sp50)) :=
  propLogic106 _ _ _ _ fact2264 fact2265 fact2269 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : PreirreducibleSpace (sp50) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(T2Space (sp50)) :=
  propLogic9 _ _ _ fact2271 fact2269 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(T25Space (sp50)) :=
  propLogic1 _ _ fact2272 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : TopologyByExample.StronglyConnectedSpace (sp50) :=
  propLogic4 _ _ fact2271 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic12 _ _ _ fact2274 fact2269 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp50)))

private theorem fact2276 : ¬(∀ S : Set (Set TopologyByExample.OmegaOne), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
    TopologyByExample.OmegaOne.not_countableChainCondition

private theorem fact2277 : ¬(TopologicalSpace.SeparableSpace TopologyByExample.OmegaOne) :=
  propLogic1 _ _ fact2276 (fun _ ↦ «conditional_rule.separable-implies-countable-chain-condition»
    (X := (TopologyByExample.OmegaOne)))

private theorem fact2278 : ¬(SecondCountableTopology TopologyByExample.OmegaOne) :=
  propLogic0 _ _ fact2277 (fun _ ↦ «conditional_rule.second-countable-implies-separable» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2279 : ¬(SecondCountableTopology (ℕ → (TopologyByExample.OmegaOne))) :=
  propLogic13 _ _ fact2278 («conditional_rule.countable-power-second-countable» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(SecondCountableTopology (sp50)) :=
  propLogic23 _ _ fact2279 («conditional_rule.closed-extension-second-countable» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10
