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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact1100 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : TopologyByExample.TotallyPathDisconnectedSpace (sp37) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact207 Shared00.fact0
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(DiscreteTopology (sp37)) :=
  propLogic155 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact3
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic155 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic152 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared02.fact191 Shared00.fact16
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(CompactSpace (sp37)) :=
  propLogic155 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact7
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(ParacompactSpace (sp37)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared00.fact22 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BingHBernsteinSpace) :=
  propLogic85 _ _ _ _ Shared00.fact17 Shared00.fact23 Shared00.fact4 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BingHBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : T2Space TopologyByExample.BridgeProfiles.Corkscrew :=
    TopologyByExample.BridgeProfiles.Corkscrew.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : T1Space TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic3 _ _ fact1115 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : T0Space TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic3 _ _ fact1116 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : RegularSpace TopologyByExample.BridgeProfiles.Corkscrew :=
    TopologyByExample.BridgeProfiles.Corkscrew.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : T25Space TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic36 _ _ _ fact1117 fact1118 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
    TopologyByExample.BridgeProfiles.Corkscrew.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(CompletelyRegularSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic38 _ _ _ fact1117 fact1120 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

private theorem fact1122 : R0Space TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic3 _ _ fact1118 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(NormalSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic39 _ _ _ fact1122 fact1121 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1123 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic1 _ _ fact1124 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew :=
    TopologyByExample.BridgeProfiles.Corkscrew.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : PreconnectedSpace TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic4 _ _ fact1126 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
    TopologyByExample.BridgeProfiles.Corkscrew.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic11 _ _ _ fact1126 fact1128 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1129 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic11 _ _ _ fact1126 fact1128 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(LocallyPathConnectedSpace TopologyByExample.BridgeProfiles.Corkscrew)
    :=
  propLogic1 _ _ fact1131 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1132 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Corkscrew) :=
    TopologyByExample.BridgeProfiles.Corkscrew.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew :=
  propLogic41 _ _ _ fact1126 fact1115 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

private theorem condition1136 : Nonempty TopologyByExample.BridgeProfiles.Corkscrew := by
  have h2290 : Nonempty TopologyByExample.BridgeProfiles.Corkscrew := inferInstance
  exact h2290

private theorem fact1137 : ¬(Subsingleton TopologyByExample.BridgeProfiles.Corkscrew) :=
  have _h2291 : Nonempty TopologyByExample.BridgeProfiles.Corkscrew := condition1136
  propLogic1 _ _ fact1134 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic9 _ _ _ fact1127 fact1137 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic1 _ _ fact1120 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic48 _ _ _ fact1117 fact1139 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic11 _ _ _ fact1126 fact1128 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1131 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1143 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic0 _ _ fact1144 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Corkscrew :=
    TopologyByExample.BridgeProfiles.Corkscrew.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(CompactSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic188 _ _ _ _ fact1115 fact1126 fact1137 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.Corkscrew) :=
  propLogic39 _ _ _ fact1115 fact1123 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.BridgeProfiles.Corkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : T2Space TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : T1Space TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic3 _ _ fact1149 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : T0Space TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic3 _ _ fact1150 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : T25Space TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic4 _ _ fact1152 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : RegularSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.not_completelyRegularSpace

private theorem fact1156 : R0Space TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic3 _ _ fact1154 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(NormalSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic39 _ _ _ fact1156 fact1155 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic0 _ _ fact1157 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic1 _ _ fact1158 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : PreconnectedSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic4 _ _ fact1160 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
  propLogic41 _ _ _ fact1160 fact1149 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.not_hasDispersionPoint

private theorem condition1164 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrew := by
  have h2332 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrew := inferInstance
  exact h2332

private theorem fact1165 : ¬(Subsingleton TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  have _h2333 : Nonempty TopologyByExample.BridgeProfiles.DeletedCorkscrew := condition1164
  propLogic1 _ _ fact1163 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic2 _ _ _ fact1162 fact1165 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic12 _ _ _ fact1160 fact1165 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic54 _ _ _ _ fact1160 fact1149 fact1165 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic1 _ _ fact1168 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

private theorem fact1170 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic27 _ _ _ fact1154 fact1155 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic0 _ _ fact1170 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic9 _ _ _ fact1160 fact1171 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic66 _ _ _ fact1152 fact1165 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic9 _ _ _ fact1161 fact1165 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic1 _ _ fact1174 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic1 _ _ fact1155 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic8 _ _ _ fact1150 fact1174 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic39 _ _ _ fact1149 fact1157 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic0 _ _ fact1178 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic0 _ _ fact1179 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew :=
    TopologyByExample.BridgeProfiles.DeletedCorkscrew.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew) :=
  propLogic0 _ _ fact1170 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedCorkscrew)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : T2Space TopologyByExample.BridgeProfiles.DeletedPlank :=
    TopologyByExample.BridgeProfiles.DeletedPlank.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : T1Space TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic3 _ _ fact1183 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : T0Space TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic3 _ _ fact1184 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.DeletedPlank :=
    TopologyByExample.BridgeProfiles.DeletedPlank.completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : RegularSpace TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic4 _ _ fact1186 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : T25Space TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic36 _ _ _ fact1185 fact1187 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic6 _ _ _ fact1186 fact1185 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(NormalSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
    TopologyByExample.BridgeProfiles.DeletedPlank.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic0 _ _ fact1190 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic1 _ _ fact1191 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank :=
    TopologyByExample.BridgeProfiles.DeletedPlank.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : PreconnectedSpace TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic4 _ _ fact1193 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank :=
  propLogic41 _ _ _ fact1193 fact1183 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
    TopologyByExample.BridgeProfiles.DeletedPlank.not_hasDispersionPoint

private theorem condition1197 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlank := by
  have h2386 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlank := inferInstance
  exact h2386

private theorem fact1198 : ¬(Subsingleton TopologyByExample.BridgeProfiles.DeletedPlank) :=
  have _h2387 : Nonempty TopologyByExample.BridgeProfiles.DeletedPlank := condition1197
  propLogic1 _ _ fact1196 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic2 _ _ _ fact1195 fact1198 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic12 _ _ _ fact1193 fact1198 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic54 _ _ _ _ fact1193 fact1183 fact1198 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic1 _ _ fact1201 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

private theorem fact1203 : ¬(TopologyByExample.FullyT4Space
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic0 _ _ fact1190 (fun _ ↦ «conditional_rule.fully-t4-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic0 _ _ fact1203 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic9 _ _ _ fact1193 fact1204 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic38 _ _ _ fact1183 fact1190 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

private theorem fact1207 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic1 _ _ fact1206 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic48 _ _ _ fact1186 fact1207 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic9 _ _ _ fact1194 fact1198 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic1 _ _ fact1209 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic9 _ _ _ fact1194 fact1207 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic8 _ _ _ fact1184 fact1209 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic39 _ _ _ fact1183 fact1190 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) :=
  propLogic0 _ _ fact1214 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.DeletedPlank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlank :=
    TopologyByExample.BridgeProfiles.DeletedPlank.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.PlankOrdinal)
    := TopologyByExample.BridgeProfiles.PlankOrdinal.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : T0Space TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic189 _ _ _ fact1217 fact1218 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : T2Space TopologyByExample.BridgeProfiles.PlankOrdinal :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : T1Space TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic3 _ _ fact1220 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : NormalSpace TopologyByExample.BridgeProfiles.PlankOrdinal :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.normalSpace

private theorem fact1223 : R0Space TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic3 _ _ fact1221 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic5 _ _ _ fact1222 fact1223 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic6 _ _ _ fact1224 fact1219 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : T25Space TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic4 _ _ fact1225 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : RegularSpace TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic4 _ _ fact1224 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic1 _ _ fact1218 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : PreconnectedSpace TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic4 _ _ fact1217 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal :=
  propLogic41 _ _ _ fact1217 fact1220 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.not_hasDispersionPoint

private theorem condition1232 : Nonempty TopologyByExample.BridgeProfiles.PlankOrdinal := by
  have h2444 : Nonempty TopologyByExample.BridgeProfiles.PlankOrdinal := inferInstance
  exact h2444

private theorem fact1233 : ¬(Subsingleton TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  have _h2445 : Nonempty TopologyByExample.BridgeProfiles.PlankOrdinal := condition1232
  propLogic1 _ _ fact1231 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic2 _ _ _ fact1230 fact1233 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic12 _ _ _ fact1217 fact1233 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic54 _ _ _ _ fact1217 fact1220 fact1233 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic1 _ _ fact1236 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic0 _ _ fact1238 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic0 _ _ fact1239 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic9 _ _ _ fact1217 fact1240 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

private theorem fact1242 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic190 _ _ _ _ fact1217 fact1231 fact1218 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic11 _ _ _ fact1222 fact1242 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic9 _ _ _ fact1229 fact1233 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic1 _ _ fact1244 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

private theorem fact1246 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic0 _ _ fact1228 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic9 _ _ _ fact1229 fact1246 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic8 _ _ _ fact1221 fact1244 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic0 _ _ fact1239 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal :=
    TopologyByExample.BridgeProfiles.PlankOrdinal.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(CompactSpace TopologyByExample.BridgeProfiles.PlankOrdinal) :=
  propLogic0 _ _ fact1238 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.PlankOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : T2Space TopologyByExample.BridgeProfiles.OrdinalSeed :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : T1Space TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic3 _ _ fact1252 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : T0Space TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic3 _ _ fact1253 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : CompletelyNormalSpace TopologyByExample.BridgeProfiles.OrdinalSeed :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : NormalSpace TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic4 _ _ fact1255 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

private theorem fact1257 : R0Space TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic3 _ _ fact1253 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic5 _ _ _ fact1256 fact1257 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic6 _ _ _ fact1258 fact1254 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : T25Space TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic4 _ _ fact1259 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : RegularSpace TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic4 _ _ fact1258 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.not_perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : PreconnectedSpace TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic4 _ _ fact1263 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed :=
  propLogic41 _ _ _ fact1263 fact1252 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.not_hasDispersionPoint

private theorem condition1267 : Nonempty TopologyByExample.BridgeProfiles.OrdinalSeed := by
  have h2500 : Nonempty TopologyByExample.BridgeProfiles.OrdinalSeed := inferInstance
  exact h2500

private theorem fact1268 : ¬(Subsingleton TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  have _h2501 : Nonempty TopologyByExample.BridgeProfiles.OrdinalSeed := condition1267
  propLogic1 _ _ fact1266 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic2 _ _ _ fact1265 fact1268 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic12 _ _ _ fact1263 fact1268 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic54 _ _ _ _ fact1263 fact1252 fact1268 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic1 _ _ fact1271 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic0 _ _ fact1262 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic0 _ _ fact1273 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic9 _ _ _ fact1263 fact1274 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

private theorem fact1276 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic1 _ _ fact1269 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic11 _ _ _ fact1256 fact1276 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic9 _ _ _ fact1264 fact1268 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic1 _ _ fact1278 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

private theorem fact1280 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic0 _ _ fact1262 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic9 _ _ _ fact1264 fact1280 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic8 _ _ _ fact1253 fact1278 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic0 _ _ fact1273 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
    TopologyByExample.BridgeProfiles.OrdinalSeed.not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(CompactSpace TopologyByExample.BridgeProfiles.OrdinalSeed) :=
  propLogic0 _ _ fact1285 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.OrdinalSeed)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : T2Space TopologyByExample.BridgeProfiles.BingH :=
    TopologyByExample.BridgeProfiles.BingH.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : T1Space TopologyByExample.BridgeProfiles.BingH :=
  propLogic3 _ _ fact1287 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : T0Space TopologyByExample.BridgeProfiles.BingH :=
  propLogic3 _ _ fact1288 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : PerfectlyNormalSpace TopologyByExample.BridgeProfiles.BingH :=
    TopologyByExample.BridgeProfiles.BingH.perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : CompletelyNormalSpace TopologyByExample.BridgeProfiles.BingH :=
  propLogic3 _ _ fact1290 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : NormalSpace TopologyByExample.BridgeProfiles.BingH :=
  propLogic4 _ _ fact1291 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

private theorem fact1293 : R0Space TopologyByExample.BridgeProfiles.BingH :=
  propLogic4 _ _ fact1290 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.BingH :=
  propLogic5 _ _ _ fact1292 fact1293 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.BingH :=
  propLogic6 _ _ _ fact1294 fact1289 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : T25Space TopologyByExample.BridgeProfiles.BingH :=
  propLogic4 _ _ fact1295 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : RegularSpace TopologyByExample.BridgeProfiles.BingH :=
  propLogic4 _ _ fact1294 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.BingH :=
    TopologyByExample.BridgeProfiles.BingH.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : PreconnectedSpace TopologyByExample.BridgeProfiles.BingH :=
  propLogic4 _ _ fact1298 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.BingH :=
  propLogic41 _ _ _ fact1298 fact1287 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.BingH) :=
    TopologyByExample.BridgeProfiles.BingH.not_hasDispersionPoint

private theorem condition1302 : Nonempty TopologyByExample.BridgeProfiles.BingH := by
  have h2558 : Nonempty TopologyByExample.BridgeProfiles.BingH := inferInstance
  exact h2558

private theorem fact1303 : ¬(Subsingleton TopologyByExample.BridgeProfiles.BingH) :=
  have _h2559 : Nonempty TopologyByExample.BridgeProfiles.BingH := condition1302
  propLogic1 _ _ fact1301 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic2 _ _ _ fact1300 fact1303 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic12 _ _ _ fact1298 fact1303 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic54 _ _ _ _ fact1298 fact1287 fact1303 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.BingH) :=
    TopologyByExample.BridgeProfiles.BingH.not_metrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.BingH) :=
  propLogic0 _ _ fact1307 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(LocallyPathConnectedSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic7 _ _ _ fact1300 fact1308 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic9 _ _ _ fact1298 fact1308 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

private theorem fact1311 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic1 _ _ fact1304 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic11 _ _ _ fact1292 fact1311 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic9 _ _ _ fact1299 fact1308 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic1 _ _ fact1313 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(ParacompactSpace TopologyByExample.BridgeProfiles.BingH) :=
    TopologyByExample.BridgeProfiles.BingH.not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(CompactSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic0 _ _ fact1315 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

private theorem fact1317 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.BingH) :=
  propLogic1 _ _ fact1316 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.BingH) :=
  propLogic9 _ _ _ fact1299 fact1317 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic8 _ _ _ fact1288 fact1313 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.BingH) :=
  propLogic0 _ _ fact1307 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.BingH)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.BingH :=
    TopologyByExample.BridgeProfiles.BingH.countablyMetacompactSpace

private theorem condition1322 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) :=
    by
  have h2593 : Nonempty (WithTopology Bool ⊤) := condition441
  let : Nonempty (WithTopology Bool ⊤) := h2593
  have h2592 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := inferInstance
  exact h2592

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(T0Space (sp53)) :=
  have _h2591 : Nonempty (ℕ → Bool) := condition290
  have _h2594 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1189 («conditional_rule.product-t0» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(T1Space (sp53)) :=
  have _h2597 : Nonempty (ℕ → Bool) := condition290
  have _h2598 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1190 («conditional_rule.product-t1» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(T2Space (sp53)) :=
  have _h2601 : Nonempty (ℕ → Bool) := condition290
  have _h2602 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1191 («conditional_rule.product-t2» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(T25Space (sp53)) :=
  have _h2605 : Nonempty (ℕ → Bool) := condition290
  have _h2606 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1195 («conditional_rule.product-urysohn» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  have _h2609 : Nonempty (ℕ → Bool) := condition290
  have _h2610 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1183 («conditional_rule.product-functionally-hausdorff» (X := (ℕ
    → Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : RegularSpace (sp53) :=
  propLogic42 _ _ _ Shared01.fact853 Shared03.fact1188 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (ℕ → Bool)) (Y := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : CompletelyRegularSpace (sp53) :=
  propLogic42 _ _ _ Shared01.fact839 Shared03.fact1178 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (ℕ → Bool)) (Y := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

private theorem fact1330 : TopologyByExample.CountablyParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ Shared03.fact1179 Shared03.fact1148
    («conditional_rule.sum-countably-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : NormalSpace (sp53) :=
  propLogic193 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact843 Shared01.fact853 Shared01.fact854
    Shared03.fact1185 fact1330 («conditional_rule.product-normal-compact-regular-second-countable»
    (X := (ℕ → Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared03.fact1187 Shared01.fact829 Shared01.fact833
    Shared01.fact835 («conditional_rule.product-first-countable-not-completely-normal» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(PerfectlyNormalSpace (sp53)) :=
  have _h2623 : Nonempty (ℕ → Bool) := condition290
  propLogic32 _ _ Shared03.fact1187 («conditional_rule.product-perfectly-normal-second-factor» (X
    := (ℕ → Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(PreconnectedSpace (sp53)) :=
  have _h2626 : Nonempty (ℕ → Bool) := condition290
  have _h2627 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact49 («conditional_rule.product-connected» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h2630 : Nonempty (ℕ → Bool) := condition290
  have _h2631 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact39 («conditional_rule.product-path-connected» (X := (ℕ → Bool))
    (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact1335 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(LocallyConnectedSpace (sp53)) :=
  have _h2636 : Nonempty (ℕ → Bool) := condition290
  have _h2637 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact72 («conditional_rule.product-locally-connected» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(LocallyPathConnectedSpace (sp53)) :=
  have _h2640 : Nonempty (ℕ → Bool) := condition290
  have _h2641 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact70 («conditional_rule.product-locally-path-connected» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact1338 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp53)))

private theorem fact1340 : ¬(TopologyByExample.TorsionHomeomorphismGroup (ℕ → Bool)) :=
    TopologyByExample.HomeoGroups.cantor_not_torsion

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(Subsingleton (ℕ → Bool)) :=
  propLogic0 _ _ fact1340 (fun _ ↦
    «conditional_rule.subsingleton-implies-torsion-homeomorphism-group» (X := (ℕ → Bool)))

private theorem fact1342 : ¬(Subsingleton ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))) :=
  propLogic1 _ _ Shared03.fact1182 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic194 _ _ _ fact1341 fact1342
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1343 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h2654 : Nonempty (ℕ → Bool) := condition290
  have _h2655 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact81 («conditional_rule.product-strongly-connected» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  have _h2658 : Nonempty (ℕ → Bool) := condition290
  have _h2659 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1193 («conditional_rule.product-totally-path-disconnected» (X :=
    (ℕ → Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(TotallyDisconnectedSpace (sp53)) :=
  have _h2662 : Nonempty (ℕ → Bool) := condition290
  have _h2663 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1192 («conditional_rule.product-totally-disconnected» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TotallySeparatedSpace (sp53)) :=
  have _h2666 : Nonempty (ℕ → Bool) := condition290
  have _h2667 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1194 («conditional_rule.product-totally-separated» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ZeroDimensionalSpace (sp53) :=
  propLogic42 _ _ _ Shared00.fact93 Shared03.fact1197 (fun _ _ ↦
    «conditional_rule.product-zero-dimensional.forward» (X := (ℕ → Bool)) (Y := ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  have _h2672 : Nonempty (ℕ → Bool) := condition290
  have _h2673 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic159 _ _ _ Shared00.fact78 («conditional_rule.product-scattered» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(DiscreteTopology (sp53)) :=
  have _h2676 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic28 _ _ Shared01.fact835 («conditional_rule.product-discrete-first-factor» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  have _h2679 : Nonempty (ℕ → Bool) := condition290
  have _h2680 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1184 («conditional_rule.product-metrizable» (X := (ℕ → Bool)) (Y
    := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  have _h2683 : Nonempty (ℕ → Bool) := condition290
  have _h2684 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1177 («conditional_rule.product-completely-metrizable» (X := (ℕ →
    Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic195 _ _ _ _ _ Shared01.fact843 Shared03.fact1181
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(CompactSpace (sp53)) :=
  have _h2689 : Nonempty (ℕ → Bool) := condition290
  have _h2690 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) := condition1322
  propLogic157 _ _ _ Shared03.fact1176 («conditional_rule.product-compact» (X := (ℕ → Bool)) (Y :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(ParacompactSpace (sp53)) :=
  have _h2693 : Nonempty (ℕ → Bool) := condition290
  propLogic32 _ _ Shared03.fact1186 («conditional_rule.product-paracompact-second-factor» (X := (ℕ
    → Bool)) (Y := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))

private theorem condition1357 : Nonempty TopologyByExample.OmegaOne := by
  have h2697 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h2697

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(PreconnectedSpace (sp67)) :=
  have _h2696 : Nonempty (ℕ → Bool) := condition290
  have _h2698 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact49 («conditional_rule.product-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h2701 : Nonempty (ℕ → Bool) := condition290
  have _h2702 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact39 («conditional_rule.product-path-connected» (X := (ℕ → Bool)) (Y
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1359 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(LocallyConnectedSpace (sp67)) :=
  have _h2707 : Nonempty (ℕ → Bool) := condition290
  have _h2708 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.product-locally-connected» (X := (ℕ → Bool))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(LocallyPathConnectedSpace (sp67)) :=
  have _h2711 : Nonempty (ℕ → Bool) := condition290
  have _h2712 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.product-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1362 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic194 _ _ _ fact1341 Shared01.fact551
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact1364 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h2721 : Nonempty (ℕ → Bool) := condition290
  have _h2722 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact81 («conditional_rule.product-strongly-connected» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ZeroDimensionalSpace (sp67) :=
  propLogic49 _ _ _ Shared00.fact93 Shared03.fact1196 (fun _ _ ↦
    «conditional_rule.product-zero-dimensional.forward» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  have _h2727 : Nonempty (ℕ → Bool) := condition290
  have _h2728 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.product-scattered» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(DiscreteTopology (sp67)) :=
  have _h2731 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic28 _ _ Shared01.fact835 («conditional_rule.product-discrete-first-factor» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(CompactSpace (sp67)) :=
  have _h2734 : Nonempty (ℕ → Bool) := condition290
  have _h2735 : Nonempty TopologyByExample.OmegaOne := condition1357
  propLogic93 _ _ _ Shared03.fact1159 («conditional_rule.product-compact» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : T0Space (sp69) :=
  propLogic138 _ _ _ Shared03.fact38 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : T1Space (sp69) :=
  propLogic138 _ _ _ Shared03.fact27 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : T2Space (sp69) :=
  propLogic138 _ _ _ Shared03.fact26 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : T25Space (sp69) :=
  propLogic138 _ _ _ Shared03.fact25 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : TopologyByExample.FunctionallyHausdorffSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact24 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : RegularSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact0 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : CompletelyRegularSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact19 Shared03.fact782 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : NormalSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact17 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : CompletelyNormalSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact14 Shared03.fact1052 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : PerfectlyNormalSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact13 Shared03.fact1051 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(PreconnectedSpace (sp69)) :=
  have _h2758 : Nonempty TopologyByExample.Butterfly := condition944
  have _h2759 : Nonempty ℚ := condition332
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologyByExample.PathPreconnectedSpace (sp69)) :=
  have _h2762 : Nonempty TopologyByExample.Butterfly := condition944
  have _h2763 : Nonempty ℚ := condition332
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Butterfly)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact1382 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(LocallyConnectedSpace (sp69)) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(LocallyPathConnectedSpace (sp69)) :=
  propLogic97 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic97 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic0 _ _ fact1381 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact40 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic12 _ _ _ fact1372 fact1388 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h2780 : Nonempty TopologyByExample.Butterfly := condition944
  have _h2781 : Nonempty ℚ := condition332
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Butterfly))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact39 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact41 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact42 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact35 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(DiscreteTopology (sp69)) :=
  propLogic100 _ _ _ Shared03.fact5 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact10 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact11 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact22 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(CompactSpace (sp69)) :=
  propLogic100 _ _ _ Shared03.fact7 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ParacompactSpace (sp69) :=
  propLogic138 _ _ _ Shared03.fact34 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Butterfly)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : T0Space (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact38 Shared00.fact570
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : T1Space (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact27 Shared00.fact551
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : T2Space (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact26 Shared00.fact548
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : T25Space (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact25 Shared00.fact573
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : TopologyByExample.FunctionallyHausdorffSpace (sp30) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact24 Shared00.fact559
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : RegularSpace (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact0 Shared00.fact566
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : CompletelyRegularSpace (sp30) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact19 Shared00.fact553
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : NormalSpace (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact17 Shared00.fact549
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : CompletelyNormalSpace (sp30) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact14 Shared00.fact546
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : PerfectlyNormalSpace (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact13 Shared00.fact545
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : PreconnectedSpace (sp30) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact20 Shared00.fact554
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic122 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic12 _ _ _ fact1402 fact1417 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic12 _ _ _ fact1402 fact1417 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(DiscreteTopology (sp30)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact5
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact22 Shared00.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(CompactSpace (sp30)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ParacompactSpace (sp30) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 Shared00.fact561 Shared03.fact34 Shared00.fact547
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(T0Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1194
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(T1Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1196
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(T2Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1197
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(T25Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1176
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : RegularSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1192 Shared03.fact0
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : CompletelyRegularSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1168 Shared03.fact19
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : NormalSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1187 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : CompletelyNormalSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1161 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1440 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) :=
  propLogic73 _ _ _ _ _ Shared02.fact498 Shared03.fact389 Shared02.fact501
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 fact1440
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1171 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1189 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1157
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(LocallyConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1181
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1183
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared01.fact1179
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic8 _ _ _ fact1443 fact1448 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp1)))

private theorem fact1450 : ¬(TopologyByExample.UltraconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact36
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic141 _ _ _ _ fact1443 fact1446 fact1450 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp1)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(DiscreteTopology (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact5
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1460 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) :=
  propLogic70 _ _ _ _ _ Shared02.fact498 Shared03.fact389 Shared02.fact491 Shared03.fact388
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 fact1460 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(CompactSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 Shared03.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1463 : ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) :=
  propLogic72 _ _ _ _ _ Shared02.fact498 Shared03.fact389 Shared02.fact505 Shared03.fact395
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ParacompactSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact1177 Shared03.fact29 fact1463 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1465 : Nonempty TopologyByExample.WarsawCircle := by
  have h2934 : Nonempty TopologyByExample.WarsawCircle := inferInstance
  exact h2934

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1466 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h2937 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h2937
  have h2936 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h2937
    exact (inferInstance))
  exact h2936

private theorem fact1467 : ¬(T0Space ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  have _h2935 : Nonempty TopologyByExample.WarsawCircle := condition1465
  have _h2938 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1468 : ¬(T0Space (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic13 _ _ fact1467 («conditional_rule.open-extension-t0» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(T0Space (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1468 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))
    (Y := (TopologyByExample.Butterfly)))

private theorem condition1470 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))
    := by
  have h2945 : Nonempty TopologyByExample.WarsawCircle := condition1465
  let : Nonempty TopologyByExample.WarsawCircle := h2945
  have h2946 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  let : Nonempty (WithTopology (ℝ) ⊤) := h2946
  have h2944 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)) := inferInstance
  exact h2944

private theorem fact1471 : ¬(T1Space (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  have _h2947 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)) := condition1470
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := ((TopologyByExample.WarsawCircle) ×
    (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(T1Space (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1471 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))
    (Y := (TopologyByExample.Butterfly)))

private theorem fact1473 : ¬(T2Space (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  have _h2952 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)) := condition1470
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := ((TopologyByExample.WarsawCircle) ×
    (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(T2Space (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1473 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))
    (Y := (TopologyByExample.Butterfly)))

private theorem fact1475 : ¬(T25Space (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  have _h2957 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)) := condition1470
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(T25Space (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1475
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1477 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  have _h2962 : Nonempty ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)) := condition1470
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1477
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(RegularSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact902
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic187 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact890
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : NormalSpace (sp4) :=
  propLogic184 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact899 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : CompletelyNormalSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact888 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact901
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : PreconnectedSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact891 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic184 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact900 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact882 Shared03.fact3
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(LocallyConnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact895
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared02.fact898
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1489 : ¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  propLogic0 _ _ Shared02.fact897 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

private theorem fact1490 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) :=
  propLogic129 _ _ _ fact1489 («conditional_rule.open-extension-locally-arc-connected» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic186 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1490
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic8 _ _ _ fact1485 fact1492 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp4)))

private theorem fact1494 : ¬(TopologyByExample.UltraconnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact36
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic141 _ _ _ _ fact1485 fact1488 fact1494 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp4)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(DiscreteTopology (sp4)) :=
  propLogic192 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact5
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic191 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic192 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1504 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

private theorem fact1505 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  propLogic3 _ _ fact1504 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic185 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1505 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(CompactSpace (sp4)) :=
  propLogic192 _ _ _ _ _ Shared02.fact892 Shared03.fact29 Shared03.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1508 : ParacompactSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ParacompactSpace (sp4) :=
  propLogic184 _ _ _ _ _ Shared02.fact892 Shared03.fact29 fact1508 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : T0Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact122 Shared03.fact38 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : T1Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact110 Shared03.fact27 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : T2Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact108 Shared03.fact26 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : T25Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact133 Shared03.fact25 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : TopologyByExample.FunctionallyHausdorffSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact120 Shared03.fact24
    («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : RegularSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact129 Shared03.fact0 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : CompletelyRegularSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact112 Shared03.fact19 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : NormalSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact109 Shared03.fact17 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : CompletelyNormalSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact106 Shared03.fact14 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : PerfectlyNormalSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact105 Shared03.fact13 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

private theorem condition1520 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h3048 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h3048

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(PreconnectedSpace (sp49)) :=
  have _h3049 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1520
  have _h3050 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h3053 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1520
  have _h3054 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1522 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : LocallyConnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact123 Shared03.fact33 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1521 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic97 _ _ _ Shared03.fact40 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic12 _ _ _ fact1511 fact1528 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h3071 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1520
  have _h3072 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(DiscreteTopology (sp49)) :=
  propLogic100 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic97 _ _ _ Shared03.fact10 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact115 Shared03.fact22 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(CompactSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ParacompactSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact107 Shared03.fact34 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : T0Space (sp28) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact162 Shared03.fact533
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(T1Space (sp28)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(T2Space (sp28)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(T25Space (sp28)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(RegularSpace (sp28)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(NormalSpace (sp28)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : PreconnectedSpace (sp28) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact351 Shared03.fact524
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TopologyByExample.PathPreconnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : LocallyConnectedSpace (sp28) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact178 Shared03.fact545
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  have _h3127 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact351 Shared03.fact524
    Shared03.fact540 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact1557 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(DiscreteTopology (sp28)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact158 Shared03.fact537
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(CompactSpace (sp28)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ParacompactSpace (sp28) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact539 Shared00.fact181 Shared03.fact523
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.KhalimskyLine)))

private theorem fact1571 : TopologyByExample.HasClosedPoint (sp66) :=
  propLogic5 _ _ _ Shared03.fact337 Shared01.fact68 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(T0Space (sp41)) :=
  propLogic47 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(T1Space (sp41)) :=
  propLogic1 _ _ fact1572 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(T2Space (sp41)) :=
  propLogic1 _ _ fact1573 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(T25Space (sp41)) :=
  propLogic1 _ _ fact1574 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic0 _ _ fact1575 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : RegularSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact366 Shared03.fact820 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : RegularSpace (sp41) :=
  propLogic81 _ _ _ fact1571 fact1577 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : CompletelyRegularSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact346 Shared03.fact819 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : CompletelyRegularSpace (sp41) :=
  propLogic61 _ _ _ fact1571 fact1579 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ParacompactSpace (sp66) :=
  propLogic101 _ _ _ Shared00.fact141 Shared01.fact221
    («conditional_rule.product-compact-paracompact» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : T2Space (sp66) :=
  propLogic5 _ _ _ Shared00.fact176 Shared01.fact44 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : NormalSpace (sp66) :=
  propLogic5 _ _ _ fact1581 fact1582 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : NormalSpace (sp41) :=
  propLogic81 _ _ _ fact1571 fact1583 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic98 _ _ _ _ _ _ _ _ _ Shared00.fact143 Shared01.fact67 Shared01.fact881 Shared01.fact191
    («conditional_rule.product-first-countable-not-completely-normal» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic120 _ _ _ fact1571 fact1585 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(PerfectlyNormalSpace (sp66)) :=
  have _h3189 : Nonempty ℝ := condition888
  propLogic28 _ _ Shared00.fact143 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic84 _ _ _ fact1571 fact1587 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : PreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared03.fact351 Shared01.fact182 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : PreconnectedSpace (sp41) :=
  propLogic61 _ _ _ fact1571 fact1589 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1591 : Nonempty (sp71) := by
  have h3198 : Nonempty (sp71) := inferInstance
  exact h3198

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h3199 : Nonempty (sp71) := condition1591
  have _h3200 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared03.fact338 («conditional_rule.product-path-connected» (X := (sp71)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  propLogic84 _ _ _ fact1571 fact1592 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1592 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic120 _ _ _ fact1571 fact1594 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : LocallyConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared00.fact178 Shared01.fact207 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : LocallyConnectedSpace (sp41) :=
  propLogic81 _ _ _ fact1571 fact1596 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(LocallyPathConnectedSpace (sp66)) :=
  have _h3213 : Nonempty (sp71) := condition1591
  have _h3214 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.product-locally-path-connected» (X :=
    (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic84 _ _ _ fact1571 fact1598
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic24 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1601 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic47 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic0 _ _ fact1604 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic1 _ _ fact1605 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic47 _ _ fact1571 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic0 _ _ fact1572 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(DiscreteTopology (sp41)) :=
  propLogic0 _ _ fact1607 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic0 _ _ fact1588 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic8 _ _ _ fact1597 fact1599 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic99 _ _ _ _ _ Shared00.fact141 Shared01.fact188
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic61 _ _ _ fact1571 fact1612
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(CompactSpace (sp66)) :=
  have _h3247 : Nonempty (sp71) := condition1591
  have _h3248 : Nonempty ℝ := condition888
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.product-compact» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(CompactSpace (sp41)) :=
  propLogic120 _ _ _ fact1571 fact1614 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ParacompactSpace (sp41) :=
  propLogic81 _ _ _ fact1571 fact1581 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : T0Space (sp66) :=
  propLogic5 _ _ _ Shared00.fact162 Shared01.fact81 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : T1Space (sp66) :=
  propLogic5 _ _ _ Shared00.fact167 Shared01.fact67 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : T25Space (sp66) :=
  propLogic5 _ _ _ Shared00.fact192 Shared00.fact965 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic5 _ _ _ Shared00.fact163 Shared00.fact945 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1598 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic167 _ _ _ Shared00.fact187 Shared01.fact46
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact1622 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h3268 : Nonempty (sp71) := condition1591
  have _h3269 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact186 («conditional_rule.product-strongly-connected» (X := (sp71))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  have _h3272 : Nonempty (sp71) := condition1591
  have _h3273 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact173 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(TotallyDisconnectedSpace (sp66)) :=
  have _h3276 : Nonempty (sp71) := condition1591
  have _h3277 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact189 («conditional_rule.product-totally-disconnected» (X :=
    (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(TotallySeparatedSpace (sp66)) :=
  have _h3280 : Nonempty (sp71) := condition1591
  have _h3281 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact191 («conditional_rule.product-totally-separated» (X := (sp71))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(ZeroDimensionalSpace (sp66)) :=
  have _h3284 : Nonempty (sp71) := condition1591
  have _h3285 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact195 («conditional_rule.product-zero-dimensional» (X := (sp71)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  have _h3288 : Nonempty (sp71) := condition1591
  have _h3289 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact184 («conditional_rule.product-scattered» (X := (sp71)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(DiscreteTopology (sp66)) :=
  have _h3292 : Nonempty ℝ := condition888
  propLogic28 _ _ Shared00.fact159 («conditional_rule.product-discrete-first-factor» (X := (sp71))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  have _h3295 : Nonempty (sp71) := condition1591
  have _h3296 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact144 («conditional_rule.product-metrizable» (X := (sp71)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  have _h3299 : Nonempty (sp71) := condition1591
  have _h3300 : Nonempty ℝ := condition888
  propLogic100 _ _ _ Shared00.fact145 («conditional_rule.product-completely-metrizable» (X :=
    (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(T0Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact353
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(T1Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact354
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(T2Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact355
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(T25Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact356
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact357
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : RegularSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact820 Shared03.fact367
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : CompletelyRegularSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact819 Shared03.fact347
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : NormalSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact216 Shared03.fact364
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : CompletelyNormalSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact178 Shared03.fact345
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact337 Shared00.fact143
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1642
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : PreconnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact182 Shared03.fact352
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact365
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact340
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : LocallyConnectedSpace (sp47) :=
  propLogic81 _ _ _ Shared03.fact337 Shared00.fact178
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : LocallyConnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact207 fact1647
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact362
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared03.fact360
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact337
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1651
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic8 _ _ _ fact1648 fact1652 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic8 _ _ _ fact1648 fact1645 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact337
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1655
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact1655 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1657
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact1657 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1659
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact337 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1661
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ Shared03.fact353 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1663
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact1661 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(DiscreteTopology (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1665
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact1642 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1667
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic8 _ _ _ fact1647 Shared03.fact362 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact358 fact1669
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic61 _ _ _ Shared03.fact337 Shared00.fact158
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact188 fact1671
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(CompactSpace (sp17)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ParacompactSpace (sp47) :=
  propLogic81 _ _ _ Shared03.fact337 Shared00.fact181
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ParacompactSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact358 Shared01.fact221 fact1674
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : T0Space (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact162 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : T1Space (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact167 Shared01.fact67
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : T2Space (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact176 Shared01.fact44
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : T25Space (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact192 Shared00.fact965
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : TopologyByExample.FunctionallyHausdorffSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact163 Shared00.fact945
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : RegularSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact366 Shared03.fact820
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : CompletelyRegularSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact346 Shared03.fact819
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : NormalSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact363 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : CompletelyNormalSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact344 Shared01.fact178
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : PreconnectedSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact351 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : LocallyConnectedSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact178 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  have _h3421 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared03.fact351 Shared01.fact182
    Shared00.fact948 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1692 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(DiscreteTopology (sp46)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact158 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(CompactSpace (sp46)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ParacompactSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact68 Shared00.fact181 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : T0Space (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact122 Shared03.fact38
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : T1Space (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact110 Shared03.fact27
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : T2Space (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact108 Shared03.fact26
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : T25Space (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact133 Shared03.fact25
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : TopologyByExample.FunctionallyHausdorffSpace (sp25) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact120 Shared03.fact24
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : RegularSpace (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact129 Shared03.fact0
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : CompletelyRegularSpace (sp25) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact112 Shared03.fact19
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : NormalSpace (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact109 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : CompletelyNormalSpace (sp25) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact106 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : PerfectlyNormalSpace (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact105 Shared03.fact13
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : PreconnectedSpace (sp25) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact113 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : LocallyConnectedSpace (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact123 Shared03.fact33
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  propLogic12 _ _ _ fact1707 fact1722 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic12 _ _ _ fact1707 fact1722 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic153 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(DiscreteTopology (sp25)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic154 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic152 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact115 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(CompactSpace (sp25)) :=
  propLogic156 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ParacompactSpace (sp25) :=
  propLogic151 _ _ _ _ _ Shared02.fact121 Shared03.fact29 Shared02.fact107 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1736 : TopologyByExample.HasClosedPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

private theorem fact1737 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1738 : ¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic47 _ _ fact1737 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(T0Space (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1738 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1740 : ¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic1 _ _ fact1738 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(T1Space (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1740 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1742 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1743 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic45 _ _ _ fact1737 fact1742
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

private theorem condition1744 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h3530 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h3530

private theorem condition1745 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology
    (ℝ) ⊤)) := by
  have h3531 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  let : Nonempty (OnePoint TopologyByExample.OpenLongRay) := h3531
  have h3532 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  let : Nonempty (WithTopology (ℝ) ⊤) := h3532
  have h3529 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    inferInstance
  exact h3529

private theorem fact1746 : ¬(RegularSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3533 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1747 : ¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic46 _ _ _ fact1737 fact1746 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

private theorem fact1748 : ¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic39 _ _ _ fact1743 fact1747 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(T2Space (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1748 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1750 : ¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic1 _ _ fact1748 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(T25Space (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1750 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1752 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) :=
  propLogic0 _ _ fact1750 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic187 _ _ _ _ _ fact1736 Shared03.fact29 fact1752
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(RegularSpace (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1747 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1755 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3551 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1756 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic44 _ _ _ fact1737 fact1755 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic187 _ _ _ _ _ fact1736 Shared03.fact29 fact1756
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1758 : NormalSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1759 : NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic45 _ _ _ fact1737 fact1758 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : NormalSpace (sp2) :=
  propLogic184 _ _ _ _ _ fact1736 Shared03.fact29 fact1759 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1761 : CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)) :=
  have _h3565 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic43 _ _ _ Shared02.fact875 Shared03.fact429
    («conditional_rule.product-indiscrete-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1762 : CompletelyNormalSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic14 _ _ fact1761 («conditional_rule.open-extension-completely-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1763 : CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic43 _ _ _ fact1737 fact1762 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : CompletelyNormalSpace (sp2) :=
  propLogic185 _ _ _ _ _ fact1736 Shared03.fact29 fact1763 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1765 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3573 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1766 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic46 _ _ _ fact1737 fact1765 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1766
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1768 : PreconnectedSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1769 : PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic43 _ _ _ fact1737 fact1768 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : PreconnectedSpace (sp2) :=
  propLogic185 _ _ _ _ _ fact1736 Shared03.fact29 fact1769 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1771 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1772 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  propLogic45 _ _ _ fact1737 fact1771 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology
    (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic184 _ _ _ _ _ fact1736 Shared03.fact29 fact1772 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1774 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) :=
  propLogic24 _ _ fact1737 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic187 _ _ _ _ _ fact1736 Shared03.fact29 fact1774 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1776 : LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)) :=
  propLogic5 _ _ _ Shared03.fact417 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1777 : LocallyConnectedSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic14 _ _ fact1776 («conditional_rule.open-extension-locally-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1778 : LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic45 _ _ _ fact1737 fact1777 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : LocallyConnectedSpace (sp2) :=
  propLogic184 _ _ _ _ _ fact1736 Shared03.fact29 fact1778 Shared03.fact33
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1780 : ¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤))) :=
  have _h3605 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  have _h3606 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1781 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  propLogic13 _ _ fact1780 («conditional_rule.open-extension-locally-path-connected» (X :=
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1782 : ¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) :=
  propLogic46 _ _ _ fact1737 fact1781
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1782
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1784 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) :=
  propLogic47 _ _ fact1737 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology
    (ℝ) ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic186 _ _ _ _ _ fact1736 Shared03.fact29 fact1784
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic8 _ _ _ fact1773 fact1786 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic8 _ _ _ fact1779 fact1783 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(DiscreteTopology (sp2)) :=
  propLogic192 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact5 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic191 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic192 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1797 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1798 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) :=
  propLogic3 _ _ fact1797 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

private theorem fact1799 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  propLogic43 _ _ _ fact1737 fact1798
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic185 _ _ _ _ _ fact1736 Shared03.fact29 fact1799 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(CompactSpace (sp2)) :=
  propLogic192 _ _ _ _ _ fact1736 Shared03.fact29 Shared03.fact7 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1802 : ParacompactSpace (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1803 : ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic45 _ _ _ fact1737 fact1802 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ParacompactSpace (sp2) :=
  propLogic184 _ _ _ _ _ fact1736 Shared03.fact29 fact1803 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1805 : ¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) :=
  have _h3656 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  have _h3657 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1806 : ¬(T0Space (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  propLogic13 _ _ fact1805 («conditional_rule.open-extension-t0» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(T0Space (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1806 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1808 : ¬(T1Space (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3663 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(T1Space (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1808 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1810 : ¬(T2Space (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3668 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(T2Space (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1810 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1812 : ¬(T25Space (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) :=
  have _h3673 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(T25Space (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1812 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1814 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  have _h3678 : Nonempty ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
    condition1745
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic187 _ _ _ _ _ fact1737 Shared03.fact29 fact1814
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(RegularSpace (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1746 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic187 _ _ _ _ _ fact1737 Shared03.fact29 fact1755
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : NormalSpace (sp3) :=
  propLogic184 _ _ _ _ _ fact1737 Shared03.fact29 fact1758 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : CompletelyNormalSpace (sp3) :=
  propLogic185 _ _ _ _ _ fact1737 Shared03.fact29 fact1762 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1765
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : PreconnectedSpace (sp3) :=
  propLogic185 _ _ _ _ _ fact1737 Shared03.fact29 fact1768 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic184 _ _ _ _ _ fact1737 Shared03.fact29 fact1771 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1823 : TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)) :=
  propLogic5 _ _ _ Shared03.fact454 Shared02.fact871 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (WithTopology (ℝ) ⊤)))

private theorem fact1824 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  have _h3700 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  have _h3701 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1825 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic91 _ _ _ fact1823 fact1824
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic185 _ _ _ _ _ fact1737 Shared03.fact29 fact1825 Shared03.fact3
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : LocallyConnectedSpace (sp3) :=
  propLogic184 _ _ _ _ _ fact1737 Shared03.fact29 fact1777 Shared03.fact33
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1781
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact1829 : ¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) :=
  propLogic0 _ _ fact1780 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

private theorem fact1830 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) :=
  propLogic129 _ _ _ fact1829 («conditional_rule.open-extension-locally-arc-connected» (X :=
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic186 _ _ _ _ _ fact1737 Shared03.fact29 fact1830
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic8 _ _ _ fact1822 fact1832 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic8 _ _ _ fact1827 fact1828 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(DiscreteTopology (sp3)) :=
  propLogic192 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact5 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic191 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic192 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic185 _ _ _ _ _ fact1737 Shared03.fact29 fact1798 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(CompactSpace (sp3)) :=
  propLogic192 _ _ _ _ _ fact1737 Shared03.fact29 Shared03.fact7 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) ×
    (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ParacompactSpace (sp3) :=
  propLogic184 _ _ _ _ _ fact1737 Shared03.fact29 fact1802 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : T0Space (sp27) :=
  propLogic105 _ _ fact1510 («conditional_rule.uniform-cone-t0» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : T1Space (sp27) :=
  propLogic105 _ _ fact1511 («conditional_rule.uniform-cone-t1» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : T2Space (sp27) :=
  propLogic4 _ _ fact1512 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : T25Space (sp27) :=
  propLogic105 _ _ fact1513 («conditional_rule.uniform-cone-urysohn» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : TopologyByExample.FunctionallyHausdorffSpace (sp27) :=
  propLogic105 _ _ fact1514 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : RegularSpace (sp27) :=
  propLogic4 _ _ fact1515 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : CompletelyRegularSpace (sp27) :=
  propLogic105 _ _ fact1516 («conditional_rule.uniform-cone-completely-regular» (X := (sp49)))

private theorem fact1853 : TopologyByExample.CountablyParacompactSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact114 Shared03.fact21 («conditional_rule.sum-countably-paracompact»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : NormalSpace (sp27) :=
  propLogic80 _ _ _ fact1517 fact1853 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : PerfectlyNormalSpace (sp27) :=
  propLogic14 _ _ fact1519 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : CompletelyNormalSpace (sp27) :=
  propLogic3 _ _ fact1855 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : PreconnectedSpace (sp27) :=
  propLogic3 _ _ fact1857 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : TopologyByExample.ArcConnectedSpace (sp27) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : LocallyConnectedSpace (sp27) :=
  propLogic4 _ _ fact1524 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic32 _ _ fact1525 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic0 _ _ fact1861 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp27)))

private theorem condition1863 : Nonempty (sp49) := by
  have h3779 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1520
  let : Nonempty TopologyByExample.BernsteinPlane.carrier := h3779
  have h3778 : Nonempty (sp49) := inferInstance
  exact h3778

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h3780 : Nonempty (sp49) := condition1863
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact1864 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  have _h3785 : Nonempty (sp49) := condition1863
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp49)))

private theorem fact1867 : ¬(Subsingleton (sp27)) :=
  propLogic1 _ _ fact1864 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic48 _ _ _ fact1857 fact1867 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic32 _ _ fact1536 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(DiscreteTopology (sp27)) :=
  propLogic0 _ _ fact1869 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic9 _ _ _ fact1858 fact1870 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic1 _ _ fact1871 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(ZeroDimensionalSpace (sp27)) :=
  have _h3800 : Nonempty (sp49) := condition1863
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  have _h3803 : Nonempty (sp49) := condition1863
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic32 _ _ fact1537 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic105 _ _ fact1538 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(CompactSpace (sp27)) :=
  propLogic32 _ _ fact1539 («conditional_rule.uniform-cone-compact-reflection» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ParacompactSpace (sp27) :=
  propLogic14 _ _ fact1540 («conditional_rule.uniform-cone-paracompact» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : T0Space (sp55) :=
  propLogic178 _ _ Shared03.fact38 Shared03.fact38 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : T1Space (sp55) :=
  propLogic178 _ _ Shared03.fact27 Shared03.fact27 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : T2Space (sp55) :=
  propLogic178 _ _ Shared03.fact26 Shared03.fact26 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : T25Space (sp55) :=
  propLogic178 _ _ Shared03.fact25 Shared03.fact25 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : TopologyByExample.FunctionallyHausdorffSpace (sp55) :=
  propLogic178 _ _ Shared03.fact24 Shared03.fact24 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : RegularSpace (sp55) :=
  propLogic178 _ _ Shared03.fact0 Shared03.fact0 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : CompletelyRegularSpace (sp55) :=
  propLogic178 _ _ Shared03.fact19 Shared03.fact19 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : NormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact17 Shared03.fact17 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : CompletelyNormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact14 Shared03.fact14 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : PerfectlyNormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact13 Shared03.fact13 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(PreconnectedSpace (sp55)) :=
  have _h3834 : Nonempty TopologyByExample.Butterfly := condition944
  have _h3835 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h3838 : Nonempty TopologyByExample.Butterfly := condition944
  have _h3839 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Butterfly)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1890 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : LocallyConnectedSpace (sp55) :=
  propLogic178 _ _ Shared03.fact33 Shared03.fact33 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : LocallyPathConnectedSpace (sp55) :=
  propLogic178 _ _ Shared03.fact32 Shared03.fact32 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : TopologyByExample.LocallyArcConnectedSpace (sp55) :=
  propLogic178 _ _ Shared03.fact2 Shared03.fact2 («conditional_rule.sum-locally-arc-connected» (X
    := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1889 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact40 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic12 _ _ _ fact1880 fact1896 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h3856 : Nonempty TopologyByExample.Butterfly := condition944
  have _h3857 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Butterfly))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact39 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact41 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact42 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact35 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(DiscreteTopology (sp55)) :=
  propLogic179 _ _ Shared03.fact5 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact10 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact11 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic178 _ _ Shared03.fact22 Shared03.fact22 («conditional_rule.sum-countably-metacompact» (X
    := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(CompactSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact7 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ParacompactSpace (sp55) :=
  propLogic178 _ _ Shared03.fact34 Shared03.fact34 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : T0Space (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact38 fact942
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(T1Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 fact941 fact945 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(T2Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 fact941 fact947 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(T25Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 fact941 fact949 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic122 _ _ _ _ _ Shared03.fact29 fact941 fact951
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(RegularSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 fact941 fact953 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic122 _ _ _ _ _ Shared03.fact29 fact941 fact955
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : NormalSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact17 fact957
    («conditional_rule.wedge-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : CompletelyNormalSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact14 fact959
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h3899 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact29 fact941 fact1918
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : PreconnectedSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact20 fact962
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact1 fact964
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : TopologyByExample.ArcConnectedSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact3 fact966
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : LocallyConnectedSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact33 fact968
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : LocallyPathConnectedSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact32 fact970
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : TopologyByExample.LocallyArcConnectedSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact2 fact972
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic8 _ _ _ fact1921 fact1926 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic8 _ _ _ fact1923 fact1926 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(DiscreteTopology (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact5 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact22 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(CompactSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact7 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.Butterfly)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ParacompactSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact29 fact941 Shared03.fact34 fact1939
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Butterfly)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Plank :=
    TopologyByExample.BridgeProfiles.Plank.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.Plank) :=
    TopologyByExample.BridgeProfiles.Plank.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : T0Space TopologyByExample.BridgeProfiles.Plank :=
  propLogic189 _ _ _ fact1941 fact1942 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.Plank)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : T2Space TopologyByExample.BridgeProfiles.Plank :=
    TopologyByExample.BridgeProfiles.Plank.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : T1Space TopologyByExample.BridgeProfiles.Plank :=
  propLogic3 _ _ fact1944 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : NormalSpace TopologyByExample.BridgeProfiles.Plank :=
    TopologyByExample.BridgeProfiles.Plank.normalSpace

private theorem fact1947 : R0Space TopologyByExample.BridgeProfiles.Plank :=
  propLogic3 _ _ fact1945 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.Plank :=
  propLogic5 _ _ _ fact1946 fact1947 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.Plank :=
  propLogic6 _ _ _ fact1948 fact1943 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : T25Space TopologyByExample.BridgeProfiles.Plank :=
  propLogic4 _ _ fact1949 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : RegularSpace TopologyByExample.BridgeProfiles.Plank :=
  propLogic4 _ _ fact1948 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic1 _ _ fact1942 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : PreconnectedSpace TopologyByExample.BridgeProfiles.Plank :=
  propLogic4 _ _ fact1941 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Plank :=
  propLogic41 _ _ _ fact1941 fact1944 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Plank) :=
    TopologyByExample.BridgeProfiles.Plank.not_hasDispersionPoint

private theorem condition1956 : Nonempty TopologyByExample.BridgeProfiles.Plank := by
  have h3966 : Nonempty TopologyByExample.BridgeProfiles.Plank := inferInstance
  exact h3966

private theorem fact1957 : ¬(Subsingleton TopologyByExample.BridgeProfiles.Plank) :=
  have _h3967 : Nonempty TopologyByExample.BridgeProfiles.Plank := condition1956
  propLogic1 _ _ fact1955 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic2 _ _ _ fact1954 fact1957 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic12 _ _ _ fact1941 fact1957 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic54 _ _ _ _ fact1941 fact1944 fact1957 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(LocallyPathConnectedSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic1 _ _ fact1960 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

private theorem fact1962 : ¬(∃ o : LinearOrder TopologyByExample.BridgeProfiles.Plank,
    @OrderTopology TopologyByExample.BridgeProfiles.Plank _ o.toPreorder) := by
  have h3979 : (∃ o : LinearOrder TopologyByExample.BridgeProfiles.Plank, @OrderTopology
    TopologyByExample.BridgeProfiles.Plank _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.Plank) := by
    let X : Type _ := TopologyByExample.BridgeProfiles.Plank
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.BridgeProfiles.Plank)
  have h3978 : ¬(∃ o : LinearOrder TopologyByExample.BridgeProfiles.Plank, @OrderTopology
    TopologyByExample.BridgeProfiles.Plank _ o.toPreorder) := propLogic1 (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.Plank) (∃ o : LinearOrder
    TopologyByExample.BridgeProfiles.Plank, @OrderTopology TopologyByExample.BridgeProfiles.Plank _
    o.toPreorder) fact1942 h3979
  exact h3978

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.Plank) :=
  propLogic0 _ _ fact1962 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic9 _ _ _ fact1941 fact1963 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

private theorem fact1965 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic190 _ _ _ _ fact1941 fact1955 fact1942 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X :=
    (TopologyByExample.BridgeProfiles.Plank)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic11 _ _ _ fact1946 fact1965 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic9 _ _ _ fact1953 fact1957 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic1 _ _ fact1967 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

private theorem fact1969 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.Plank) :=
  propLogic0 _ _ fact1952 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic9 _ _ _ fact1953 fact1969 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic8 _ _ _ fact1945 fact1967 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic0 _ _ fact1952 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Plank) :=
  propLogic0 _ _ fact1972 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Plank :=
    TopologyByExample.BridgeProfiles.Plank.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(CompactSpace TopologyByExample.BridgeProfiles.Plank) :=
  propLogic188 _ _ _ _ fact1944 fact1941 fact1957 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Plank)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ParacompactSpace TopologyByExample.BridgeProfiles.Plank :=
    TopologyByExample.BridgeProfiles.Plank.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : T2Space TopologyByExample.BridgeProfiles.ClosedOrdinal :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : T1Space TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic3 _ _ fact1977 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : T0Space TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic3 _ _ fact1978 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : CompletelyNormalSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : NormalSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic4 _ _ fact1980 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

private theorem fact1982 : R0Space TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic3 _ _ fact1978 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic5 _ _ _ fact1981 fact1982 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic6 _ _ _ fact1983 fact1979 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : T25Space TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic4 _ _ fact1984 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : RegularSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic4 _ _ fact1983 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(PerfectlyNormalSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)
    := TopologyByExample.BridgeProfiles.ClosedOrdinal.not_perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : PreconnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic4 _ _ fact1988 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal :=
  propLogic41 _ _ _ fact1988 fact1977 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.not_hasDispersionPoint

private theorem condition1992 : Nonempty TopologyByExample.BridgeProfiles.ClosedOrdinal := by
  have h4024 : Nonempty TopologyByExample.BridgeProfiles.ClosedOrdinal := inferInstance
  exact h4024

private theorem fact1993 : ¬(Subsingleton TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  have _h4025 : Nonempty TopologyByExample.BridgeProfiles.ClosedOrdinal := condition1992
  propLogic1 _ _ fact1991 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic2 _ _ _ fact1990 fact1993 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic12 _ _ _ fact1988 fact1993 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)
    :=
  propLogic54 _ _ _ _ fact1988 fact1977 fact1993 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic1 _ _ fact1996 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic0 _ _ fact1987 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic0 _ _ fact1998 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic9 _ _ _ fact1988 fact1999 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

private theorem fact2001 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic1 _ _ fact1994 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic11 _ _ _ fact1981 fact2001 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic9 _ _ _ fact1989 fact1993 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)
    :=
  propLogic1 _ _ fact2003 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

private theorem fact2005 : ¬(IndiscreteTopology TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic0 _ _ fact1987 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic9 _ _ _ fact1989 fact2005 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic8 _ _ _ fact1978 fact2003 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic0 _ _ fact1998 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(CompactSpace TopologyByExample.BridgeProfiles.ClosedOrdinal) :=
  propLogic188 _ _ _ _ fact1977 fact1988 fact1993 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.ClosedOrdinal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ParacompactSpace TopologyByExample.BridgeProfiles.ClosedOrdinal :=
    TopologyByExample.BridgeProfiles.ClosedOrdinal.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : T2Space TopologyByExample.BridgeProfiles.Point :=
    TopologyByExample.BridgeProfiles.Point.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : T1Space TopologyByExample.BridgeProfiles.Point :=
  propLogic3 _ _ fact2012 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : T0Space TopologyByExample.BridgeProfiles.Point :=
  propLogic3 _ _ fact2013 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ParacompactSpace TopologyByExample.BridgeProfiles.Point :=
    TopologyByExample.BridgeProfiles.Point.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : NormalSpace TopologyByExample.BridgeProfiles.Point :=
  propLogic5 _ _ _ fact2015 fact2012 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : PerfectlyNormalSpace TopologyByExample.BridgeProfiles.Point :=
    TopologyByExample.BridgeProfiles.Point.perfectlyNormalSpace

private theorem fact2018 : R0Space TopologyByExample.BridgeProfiles.Point :=
  propLogic4 _ _ fact2017 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : CompletelyRegularSpace TopologyByExample.BridgeProfiles.Point :=
  propLogic5 _ _ _ fact2016 fact2018 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.Point :=
  propLogic6 _ _ _ fact2019 fact2014 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : T25Space TopologyByExample.BridgeProfiles.Point :=
  propLogic4 _ _ fact2020 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : RegularSpace TopologyByExample.BridgeProfiles.Point :=
  propLogic4 _ _ fact2019 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : CompletelyNormalSpace TopologyByExample.BridgeProfiles.Point :=
  propLogic3 _ _ fact2017 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Point :=
    TopologyByExample.BridgeProfiles.Point.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : PreconnectedSpace TopologyByExample.BridgeProfiles.Point :=
  propLogic4 _ _ fact2024 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Point :=
  propLogic41 _ _ _ fact2024 fact2012 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Point) :=
    TopologyByExample.BridgeProfiles.Point.not_hasDispersionPoint

private theorem condition2028 : Nonempty TopologyByExample.BridgeProfiles.Point := by
  have h4082 : Nonempty TopologyByExample.BridgeProfiles.Point := inferInstance
  exact h4082

private theorem fact2029 : ¬(Subsingleton TopologyByExample.BridgeProfiles.Point) :=
  have _h4083 : Nonempty TopologyByExample.BridgeProfiles.Point := condition2028
  propLogic1 _ _ fact2027 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic2 _ _ _ fact2026 fact2029 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic12 _ _ _ fact2024 fact2029 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(LocallyConnectedSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic54 _ _ _ _ fact2024 fact2012 fact2029 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Point) :=
    TopologyByExample.BridgeProfiles.Point.not_metrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(DiscreteTopology TopologyByExample.BridgeProfiles.Point) :=
  propLogic0 _ _ fact2033 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(LocallyPathConnectedSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic7 _ _ _ fact2026 fact2034 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic9 _ _ _ fact2024 fact2034 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

private theorem fact2037 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic1 _ _ fact2030 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic11 _ _ _ fact2016 fact2037 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic9 _ _ _ fact2025 fact2034 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic1 _ _ fact2039 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic48 _ _ _ fact2014 fact2040 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic8 _ _ _ fact2013 fact2039 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Point) :=
  propLogic0 _ _ fact2033 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BridgeProfiles.Point)))

private theorem fact2044 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BridgeProfiles.Point :=
  propLogic3 _ _ fact2017 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Point :=
  propLogic3 _ _ fact2044 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ¬(CompactSpace TopologyByExample.BridgeProfiles.Point) :=
  propLogic188 _ _ _ _ fact2012 fact2024 fact2029 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.BridgeProfiles.Point)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : TopologyByExample.HasClosedPoint (sp65) :=
  propLogic3 _ _ Shared00.fact69 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X
    := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : T0Space (sp65) :=
  propLogic26 _ _ Shared01.fact861 («conditional_rule.closed-extension-t0» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : T0Space (sp39) :=
  propLogic184 _ _ _ _ _ Shared00.fact69 fact2047 Shared01.fact861 fact2048
    («conditional_rule.wedge-t0» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(T1Space (sp65)) :=
  have _h4124 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(T1Space (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2050 («conditional_rule.wedge-t1» (X := (ℕ →
    Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(T2Space (sp65)) :=
  have _h4129 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(T2Space (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2052 («conditional_rule.wedge-t2» (X := (ℕ →
    Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(T25Space (sp65)) :=
  propLogic1 _ _ fact2052 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(T25Space (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2054 («conditional_rule.wedge-urysohn» (X :=
    (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic0 _ _ fact2054 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic192 _ _ _ _ _ Shared00.fact69 fact2047 fact2056
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(RegularSpace (sp65)) :=
  have _h4142 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(RegularSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2058 («conditional_rule.wedge-regular» (X :=
    (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic0 _ _ fact2058 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic192 _ _ _ _ _ Shared00.fact69 fact2047 fact2060
    («conditional_rule.wedge-completely-regular» (X := (ℕ → Bool)) (Y := (sp65)))

private theorem fact2062 : PreirreducibleSpace (sp65) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : TopologyByExample.StronglyConnectedSpace (sp65) :=
  propLogic4 _ _ fact2062 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp65)))

private theorem fact2064 : ¬(TopologyByExample.UltraconnectedSpace (ℕ → Bool)) :=
  propLogic13 _ _ Shared00.fact285 («conditional_rule.countable-power-ultraconnected» (X := (Bool)))

private theorem fact2065 : ¬(TopologyByExample.UltraconnectedSpace (sp65)) :=
  propLogic23 _ _ fact2064 («conditional_rule.closed-extension-ultraconnected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(NormalSpace (sp65)) :=
  propLogic8 _ _ _ fact2063 fact2065 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(NormalSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2066 («conditional_rule.wedge-normal» (X :=
    (ℕ → Bool)) (Y := (sp65)))

private theorem fact2068 : ¬(TopologyByExample.HereditarilyConnectedSpace (ℕ → Bool)) :=
  propLogic0 _ _ Shared00.fact70 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X := (ℕ → Bool)))

private theorem fact2069 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp65)) :=
  propLogic23 _ _ fact2068 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℕ →
    Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic2 _ _ _ fact2062 fact2069 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic192 _ _ _ _ _ Shared00.fact69 fact2047 fact2070
    («conditional_rule.wedge-completely-normal» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(PerfectlyNormalSpace (sp65)) :=
  have _h4171 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2072
    («conditional_rule.wedge-perfectly-normal» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(PreconnectedSpace (sp39)) :=
  propLogic187 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact49
    («conditional_rule.wedge-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact39
    («conditional_rule.wedge-path-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic187 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact40
    («conditional_rule.wedge-arc-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(LocallyConnectedSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact72
    («conditional_rule.wedge-locally-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact70
    («conditional_rule.wedge-locally-path-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact71
    («conditional_rule.wedge-locally-arc-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact2074 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact2080 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact81
    («conditional_rule.wedge-strongly-connected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic1 _ _ fact2050 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2083
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(TotallyDisconnectedSpace (sp65)) :=
  have _h4198 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2085
    («conditional_rule.wedge-totally-disconnected» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TotallySeparatedSpace (sp65)) :=
  have _h4203 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2087
    («conditional_rule.wedge-totally-separated» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h4208 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2089
    («conditional_rule.wedge-zero-dimensional» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic186 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact78
    («conditional_rule.wedge-scattered» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(DiscreteTopology (sp39)) :=
  propLogic187 _ _ _ _ _ Shared00.fact69 fact2047 Shared01.fact835
    («conditional_rule.wedge-discrete» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic0 _ _ fact2052 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic191 _ _ _ _ _ Shared00.fact69 fact2047 fact2093 («conditional_rule.wedge-metrizable» (X
    := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic0 _ _ fact2093 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic192 _ _ _ _ _ Shared00.fact69 fact2047 fact2095
    («conditional_rule.wedge-completely-metrizable» (X := (ℕ → Bool)) (Y := (sp65)))

private theorem fact2097 : CountablyCompactSpace (ℕ → Bool) :=
  propLogic4 _ _ Shared01.fact843 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X
    := (ℕ → Bool)))

private theorem fact2098 : CountablyCompactSpace (sp65) :=
  propLogic26 _ _ fact2097 («conditional_rule.closed-extension-countably-compact» (X := (ℕ → Bool)))

private theorem fact2099 : TopologyByExample.CountablyParacompactSpace (sp65) :=
  propLogic4 _ _ fact2098 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic3 _ _ fact2099 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic185 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact55 fact2100
    («conditional_rule.wedge-countably-metacompact» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : CompactSpace (sp65) :=
  propLogic26 _ _ Shared01.fact843 («conditional_rule.closed-extension-compact» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : CompactSpace (sp39) :=
  propLogic185 _ _ _ _ _ Shared00.fact69 fact2047 Shared01.fact843 fact2102
    («conditional_rule.wedge-compact» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ParacompactSpace (sp65) :=
  propLogic4 _ _ fact2102 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ParacompactSpace (sp39) :=
  propLogic184 _ _ _ _ _ Shared00.fact69 fact2047 Shared00.fact75 fact2104
    («conditional_rule.wedge-paracompact» (X := (ℕ → Bool)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(T0Space (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact842
    («conditional_rule.wedge-t0» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(T1Space (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact843
    («conditional_rule.wedge-t1» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(T2Space (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact844
    («conditional_rule.wedge-t2» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(T25Space (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact848
    («conditional_rule.wedge-urysohn» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic173 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact828
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(RegularSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact841
    («conditional_rule.wedge-regular» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic173 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact824
    («conditional_rule.wedge-completely-regular» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : NormalSpace (sp34) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact74 Shared00.fact837
    («conditional_rule.wedge-normal» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : CompletelyNormalSpace (sp34) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact45 Shared00.fact823
    («conditional_rule.wedge-completely-normal» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact840
    («conditional_rule.wedge-perfectly-normal» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(PreconnectedSpace (sp34)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact49
    («conditional_rule.wedge-connected» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact39
    («conditional_rule.wedge-path-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact40
    («conditional_rule.wedge-arc-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact72
    («conditional_rule.wedge-locally-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact70
    («conditional_rule.wedge-locally-path-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact71
    («conditional_rule.wedge-locally-arc-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact2116 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact2122 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact81
    («conditional_rule.wedge-strongly-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact846
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact845
    («conditional_rule.wedge-totally-disconnected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact847
    («conditional_rule.wedge-totally-separated» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact849
    («conditional_rule.wedge-zero-dimensional» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact78
    («conditional_rule.wedge-scattered» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(DiscreteTopology (sp34)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared01.fact835
    («conditional_rule.wedge-discrete» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact836
    («conditional_rule.wedge-metrizable» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic173 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact820
    («conditional_rule.wedge-completely-metrizable» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact55 Shared00.fact827
    («conditional_rule.wedge-countably-metacompact» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact2134 : CompactSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : CompactSpace (sp34) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared01.fact843 fact2134
    («conditional_rule.wedge-compact» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ParacompactSpace (sp34) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 Shared00.fact829 Shared00.fact75 Shared00.fact838
    («conditional_rule.wedge-paracompact» (X := (ℕ → Bool)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : T0Space ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact861 Shared01.fact1003 («conditional_rule.sum-t0» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(T1Space ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(T2Space ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(T25Space ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (ℕ → Bool)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(RegularSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (ℕ → Bool)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(CompletelyRegularSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (ℕ → Bool))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : NormalSpace ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared00.fact74 Shared01.fact1021 («conditional_rule.sum-normal» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : CompletelyNormalSpace ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared00.fact45 Shared01.fact1015 («conditional_rule.sum-completely-normal» (X
    := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(PerfectlyNormalSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (ℕ → Bool)) (Y
    := (Prop)))

private theorem condition2147 : Nonempty Prop := by
  have h4325 : Nonempty Prop := inferInstance
  exact h4325

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(PreconnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  have _h4324 : Nonempty (ℕ → Bool) := condition290
  have _h4326 : Nonempty Prop := condition2147
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  have _h4329 : Nonempty (ℕ → Bool) := condition290
  have _h4330 : Nonempty Prop := condition2147
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic0 _ _ fact2149 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((ℕ → Bool) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(LocallyConnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.sum-locally-connected» (X := (ℕ → Bool)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.sum-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact71 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → Bool))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic0 _ _ fact2148 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := ((ℕ →
    Bool) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic1 _ _ fact2154 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    ((ℕ → Bool) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  have _h4345 : Nonempty (ℕ → Bool) := condition290
  have _h4346 : Nonempty Prop := condition2147
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ⊕ (Prop)))
    :=
  propLogic93 _ _ _ Shared01.fact1036 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(TotallyDisconnectedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1035 («conditional_rule.sum-totally-disconnected» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TotallySeparatedSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1037 («conditional_rule.sum-totally-separated» (X := (ℕ → Bool))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(ZeroDimensionalSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1039 («conditional_rule.sum-zero-dimensional» (X := (ℕ → Bool)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.sum-scattered» (X := (ℕ → Bool)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(DiscreteTopology ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared01.fact835 («conditional_rule.sum-discrete» (X := (ℕ → Bool)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1013 («conditional_rule.sum-metrizable» (X := (ℕ → Bool)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1014 («conditional_rule.sum-completely-metrizable» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared00.fact55 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℕ → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : CompactSpace ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact843 Shared01.fact1012 («conditional_rule.sum-compact» (X := (ℕ →
    Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ParacompactSpace ((ℕ → Bool) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared00.fact75 Shared01.fact1032 («conditional_rule.sum-paracompact» (X := (ℕ
    → Bool)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : T0Space (sp63) :=
  propLogic137 _ _ _ Shared01.fact861 Shared03.fact941 («conditional_rule.sum-t0» (X := (ℕ → Bool))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : T1Space (sp63) :=
  propLogic137 _ _ _ Shared01.fact829 Shared00.fact657 («conditional_rule.sum-t1» (X := (ℕ → Bool))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : T2Space (sp63) :=
  propLogic137 _ _ _ Shared01.fact864 Shared01.fact890 («conditional_rule.sum-t2» (X := (ℕ → Bool))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : T25Space (sp63) :=
  propLogic137 _ _ _ Shared01.fact876 Shared00.fact666 («conditional_rule.sum-urysohn» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : TopologyByExample.FunctionallyHausdorffSpace (sp63) :=
  propLogic137 _ _ _ Shared01.fact849 Shared00.fact636
    («conditional_rule.sum-functionally-hausdorff» (X := (ℕ → Bool)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : RegularSpace (sp63) :=
  propLogic137 _ _ _ Shared01.fact853 Shared02.fact506 («conditional_rule.sum-regular» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : CompletelyRegularSpace (sp63) :=
  propLogic137 _ _ _ Shared01.fact839 Shared02.fact488 («conditional_rule.sum-completely-regular»
    (X := (ℕ → Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : NormalSpace (sp63) :=
  propLogic137 _ _ _ Shared00.fact74 Shared03.fact468 («conditional_rule.sum-normal» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : CompletelyNormalSpace (sp63) :=
  propLogic137 _ _ _ Shared00.fact45 Shared03.fact429 («conditional_rule.sum-completely-normal» (X
    := (ℕ → Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic93 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (ℕ → Bool)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(PreconnectedSpace (sp63)) :=
  have _h4391 : Nonempty (ℕ → Bool) := condition290
  have _h4392 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → Bool)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  have _h4395 : Nonempty (ℕ → Bool) := condition290
  have _h4396 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → Bool)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact2179 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.sum-locally-connected» (X := (ℕ → Bool)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.sum-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic68 _ _ _ Shared00.fact71 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → Bool))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic0 _ _ fact2178 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic12 _ _ _ fact2169 fact2185 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  have _h4413 : Nonempty (ℕ → Bool) := condition290
  have _h4414 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1744
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → Bool)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (ℕ → Bool))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (ℕ → Bool)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (ℕ → Bool)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.sum-scattered» (X := (ℕ → Bool)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(DiscreteTopology (sp63)) :=
  propLogic68 _ _ _ Shared01.fact835 («conditional_rule.sum-discrete» (X := (ℕ → Bool)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (ℕ → Bool)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic93 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic137 _ _ _ Shared00.fact55 Shared03.fact445 («conditional_rule.sum-countably-metacompact»
    (X := (ℕ → Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : CompactSpace (sp63) :=
  propLogic137 _ _ _ Shared01.fact843 Shared03.fact442 («conditional_rule.sum-compact» (X := (ℕ →
    Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ParacompactSpace (sp63) :=
  propLogic137 _ _ _ Shared00.fact75 Shared02.fact504 («conditional_rule.sum-paracompact» (X := (ℕ
    → Bool)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T0Space (sp64)) :=
  propLogic47 _ _ Shared00.fact69 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (ℕ →
    Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T1Space (sp64)) :=
  propLogic1 _ _ fact2198 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(T2Space (sp64)) :=
  propLogic1 _ _ fact2199 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(T25Space (sp64)) :=
  propLogic1 _ _ fact2200 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic0 _ _ fact2201 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : RegularSpace (sp64) :=
  propLogic45 _ _ _ Shared00.fact69 Shared01.fact853
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : CompletelyRegularSpace (sp64) :=
  propLogic43 _ _ _ Shared00.fact69 Shared01.fact839
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : NormalSpace (sp64) :=
  propLogic45 _ _ _ Shared00.fact69 Shared00.fact74
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : CompletelyNormalSpace (sp64) :=
  propLogic43 _ _ _ Shared00.fact69 Shared00.fact45
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : PerfectlyNormalSpace (ℕ → Bool) :=
  propLogic4 _ _ Shared00.fact73 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X
    := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : PerfectlyNormalSpace (sp64) :=
  propLogic45 _ _ _ Shared00.fact69 fact2207
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(PreconnectedSpace (sp64)) :=
  propLogic44 _ _ _ Shared00.fact69 Shared00.fact49
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  propLogic46 _ _ _ Shared00.fact69 Shared00.fact39
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic44 _ _ _ Shared00.fact69 Shared00.fact40
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(LocallyConnectedSpace (sp64)) :=
  propLogic46 _ _ _ Shared00.fact69 Shared00.fact72
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic46 _ _ _ Shared00.fact69 Shared00.fact70
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic47 _ _ Shared00.fact69
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic24 _ _ Shared00.fact69 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact2215 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  propLogic47 _ _ Shared00.fact69 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic47 _ _ Shared00.fact69
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic0 _ _ fact2218 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic1 _ _ fact2219 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic47 _ _ Shared00.fact69 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic0 _ _ fact2198 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(DiscreteTopology (sp64)) :=
  propLogic0 _ _ fact2212 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic0 _ _ fact2200 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic0 _ _ fact2224 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic43 _ _ _ Shared00.fact69 Shared00.fact55
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : CompactSpace (sp64) :=
  propLogic43 _ _ _ Shared00.fact69 Shared01.fact843
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ParacompactSpace (sp64) :=
  propLogic45 _ _ _ Shared00.fact69 Shared00.fact75
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(T0Space (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact351
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(T1Space (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact352
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(T2Space (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact340
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(T25Space (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact341
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact342
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(RegularSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact339
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01
