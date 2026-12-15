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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1081 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic93 _ _ _ fact1083 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic1 _ _ fact1083 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic93 _ _ _ fact1085 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic47 _ _ Shared01.fact485 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic93 _ _ _ fact1087 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic0 _ _ fact1047 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic93 _ _ _ fact1089 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

private theorem fact1091 : ¬(WeaklyLocallyCompactSpace TopologyByExample.KirchSpace) :=
  propLogic27 _ _ _ Shared02.fact798 Shared02.fact807 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.KirchSpace)))

private theorem fact1092 : ¬(WeaklyLocallyCompactSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 fact1091
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(DiscreteTopology (sp65)) :=
  propLogic0 _ _ fact1092 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(DiscreteTopology (sp37)) :=
  propLogic93 _ _ _ fact1093 («conditional_rule.sum-discrete» (X := (TopologyByExample.KirchSpace))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic0 _ _ fact1057 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic93 _ _ _ fact1095 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic8 _ _ _ fact1072 fact1074 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic93 _ _ _ fact1097 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic43 _ _ _ Shared01.fact485 Shared01.fact481
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic137 _ _ _ Shared01.fact481 fact1099 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(CompactSpace (sp65)) :=
  propLogic44 _ _ _ Shared01.fact485 Shared01.fact471
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(CompactSpace (sp37)) :=
  propLogic93 _ _ _ fact1101 («conditional_rule.sum-compact» (X := (TopologyByExample.KirchSpace))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(ParacompactSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared01.fact490
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(ParacompactSpace (sp37)) :=
  propLogic93 _ _ _ fact1103 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : T0Space (sp70) :=
  propLogic138 _ _ _ Shared03.fact533 Shared02.fact839 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(T1Space (sp70)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(T2Space (sp70)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(T25Space (sp70)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(RegularSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(NormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(PreconnectedSpace (sp70)) :=
  have _h2242 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h2243 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h2246 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h2247 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1116 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : LocallyConnectedSpace (sp70) :=
  propLogic138 _ _ _ Shared03.fact545 Shared02.fact826 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact1115 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic8 _ _ _ fact1118 fact1116 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h2262 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h2263 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic97 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(DiscreteTopology (sp70)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared03.fact537 Shared01.fact481
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(CompactSpace (sp70)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(ParacompactSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : T0Space (sp75) :=
  propLogic105 _ _ Shared02.fact839 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : T0Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact839 fact1135 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : T1Space (sp75) :=
  propLogic105 _ _ Shared02.fact799 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : T1Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact799 fact1137 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : T2Space (sp75) :=
  propLogic4 _ _ Shared02.fact798 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : T2Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact798 fact1139 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(T25Space (sp45)) :=
  propLogic100 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(RegularSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(NormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

private theorem condition1148 : Nonempty (sp75) := by
  have h2315 : Nonempty (sp75) := inferInstance
  exact h2315

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(PreconnectedSpace (sp45)) :=
  have _h2314 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2316 : Nonempty (sp75) := condition1148
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h2319 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2320 : Nonempty (sp75) := condition1148
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact1150 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : LocallyConnectedSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact826 Shared00.fact1033 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact1149 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact1045 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact1138 fact1156 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h2337 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h2338 : Nonempty (sp75) := condition1148
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(DiscreteTopology (sp45)) :=
  propLogic100 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic105 _ _ Shared01.fact481 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared01.fact481 fact1166 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(CompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(ParacompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : PreconnectedSpace (sp65) :=
  propLogic43 _ _ _ Shared01.fact485 Shared02.fact820
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  propLogic46 _ _ _ Shared01.fact485 Shared01.fact491
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic44 _ _ _ Shared01.fact485 Shared01.fact462
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic24 _ _ Shared01.fact485 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1173 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  propLogic47 _ _ Shared01.fact485
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)))

private theorem fact1176 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact1177 : T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic105 _ _ Shared03.fact533 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact839 fact1177
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

private theorem fact1179 : ¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))) :=
  propLogic107 _ _ Shared03.fact550 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(T1Space (sp18)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1176 fact1179 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

private theorem fact1181 : ¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))) :=
  propLogic32 _ _ Shared03.fact529 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(T2Space (sp18)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1176 fact1181 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(T25Space (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(RegularSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(NormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact809 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

private theorem fact1190 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact1191 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic3 _ _ fact1190 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact820 fact1191
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

private theorem fact1195 : LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic4 _ _ Shared03.fact545 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : LocallyConnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact826 fact1195
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))) :=
  have _h2423 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1176 fact1199
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic8 _ _ _ fact1196 fact1200 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic8 _ _ _ fact1196 fact1193 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))) :=
  propLogic1 _ _ fact1179 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1176 fact1203
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(DiscreteTopology (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)) :=
  propLogic105 _ _ Shared03.fact537 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact481 fact1212
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(CompactSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(ParacompactSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1176 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : TopologyByExample.HasClosedPoint (sp75) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : T0Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact839 fact1135
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : T1Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact799 fact1137
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : T2Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact798 fact1139
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(T25Space (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(RegularSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(NormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact809 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : PreconnectedSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact820 Shared00.fact1031
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : LocallyConnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact826 Shared00.fact1033
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1216 Shared00.fact1045
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic12 _ _ _ fact1218 fact1233 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic12 _ _ _ fact1218 fact1233 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact1216 Shared00.fact1043
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(DiscreteTopology (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact481 fact1166
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(CompactSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(ParacompactSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact1216 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(T0Space (sp42)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(T1Space (sp42)) :=
  propLogic1 _ _ fact1247 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic45 _ _ _ fact1216 Shared00.fact1030
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic24 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(T2Space (sp42)) :=
  propLogic10 _ _ _ fact1249 fact1250 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact1251 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic0 _ _ fact1252 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(RegularSpace (sp75)) :=
  propLogic32 _ _ Shared02.fact807 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(RegularSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 fact1254 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(CompletelyRegularSpace (sp75)) :=
  propLogic107 _ _ Shared02.fact808 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic44 _ _ _ fact1216 fact1256 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(NormalSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 Shared00.fact1042 («conditional_rule.indiscrete-tail-blowup-normal» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic44 _ _ _ fact1216 Shared00.fact1029
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(PerfectlyNormalSpace (sp75)) :=
  propLogic13 _ _ Shared01.fact492 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 fact1260 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : PreconnectedSpace (sp42) :=
  propLogic43 _ _ _ fact1216 Shared00.fact1031 («conditional_rule.indiscrete-tail-blowup-connected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : LocallyConnectedSpace (sp42) :=
  propLogic45 _ _ _ fact1216 Shared00.fact1033
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 Shared00.fact1041
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic24 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact1266 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic0 _ _ fact1269 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact1251 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic0 _ _ fact1247 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp42)))

private theorem fact1274 : ¬(WeaklyLocallyCompactSpace (sp75)) :=
  propLogic107 _ _ Shared01.fact471 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.KirchSpace)))

private theorem fact1275 : ¬(WeaklyLocallyCompactSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 fact1274
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact1275 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic0 _ _ fact1255 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic8 _ _ _ fact1263 fact1264 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic43 _ _ _ fact1216 fact1166
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(CompactSpace (sp75)) :=
  propLogic32 _ _ Shared01.fact471 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(CompactSpace (sp42)) :=
  propLogic44 _ _ _ fact1216 fact1280 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(ParacompactSpace (sp75)) :=
  propLogic13 _ _ Shared01.fact490 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(ParacompactSpace (sp42)) :=
  propLogic46 _ _ _ fact1216 fact1282 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared00.fact133 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(T1Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact841
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(T2Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact842
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(T25Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact846
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact817
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(RegularSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact835
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact812
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : NormalSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact469 Shared02.fact831
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact811
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact439 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact438 Shared02.fact833
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact802
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : LocallyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact420 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact829
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact825
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic62 _ _ Shared01.fact496 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.KirchSpace)))

private theorem condition1301 : Nontrivial TopologyByExample.LongLine := by
  have h2626 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2626

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h2627 : Nontrivial TopologyByExample.LongLine := condition1301
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact439 Shared02.fact813
    fact1300 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1302 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact449 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(ParacompactSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared02.fact818 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(T0Space (sp41)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(T1Space (sp41)) :=
  propLogic1 _ _ fact1316 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(T2Space (sp41)) :=
  propLogic1 _ _ fact1317 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(T25Space (sp41)) :=
  propLogic1 _ _ fact1318 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic0 _ _ fact1319 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(RegularSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 fact1254 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic44 _ _ _ fact1216 fact1256 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(NormalSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 Shared00.fact1042 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic44 _ _ _ fact1216 Shared00.fact1029
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 fact1260 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : PreconnectedSpace (sp41) :=
  propLogic43 _ _ _ fact1216 Shared00.fact1031 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : TopologyByExample.PathPreconnectedSpace (sp41) :=
  propLogic45 _ _ _ fact1216 Shared00.fact1030
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : TopologyByExample.ArcConnectedSpace (sp41) :=
  propLogic43 _ _ _ fact1216 Shared00.fact1018
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : LocallyConnectedSpace (sp41) :=
  propLogic45 _ _ _ fact1216 Shared00.fact1033
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 Shared00.fact1041
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic24 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1332 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic0 _ _ fact1335 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic1 _ _ fact1336 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic47 _ _ fact1216 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic0 _ _ fact1316 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp41)))

private theorem fact1340 : ¬(WeaklyLocallyCompactSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 fact1274
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(DiscreteTopology (sp41)) :=
  propLogic0 _ _ fact1340 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic0 _ _ fact1321 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic8 _ _ _ fact1329 fact1330 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic43 _ _ _ fact1216 fact1166
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(CompactSpace (sp41)) :=
  propLogic44 _ _ _ fact1216 fact1280 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(ParacompactSpace (sp41)) :=
  propLogic46 _ _ _ fact1216 fact1282 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(T25Space (sp75)) :=
  propLogic107 _ _ Shared01.fact483 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic107 _ _ Shared01.fact484 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic0 _ _ Shared00.fact1041 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ Shared00.fact1020 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic32 _ _ Shared01.fact472 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(DiscreteTopology (sp75)) :=
  propLogic0 _ _ fact1351 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic9 _ _ _ Shared00.fact1031 fact1352 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic0 _ _ fact1347 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(ZeroDimensionalSpace (sp75)) :=
  have _h2734 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  have _h2737 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic32 _ _ Shared01.fact473
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : T0Space (sp50) :=
  propLogic105 _ _ fact398 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : T1Space (sp50) :=
  propLogic105 _ _ fact397 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : T2Space (sp50) :=
  propLogic4 _ _ fact402 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : T25Space (sp50) :=
  propLogic105 _ _ fact401 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic107 _ _ fact410 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(RegularSpace (sp50)) :=
  propLogic32 _ _ fact406 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(CompletelyRegularSpace (sp50)) :=
  propLogic107 _ _ fact413 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(NormalSpace (sp50)) :=
  propLogic32 _ _ fact416 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic32 _ _ fact418 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic13 _ _ fact420 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : PreconnectedSpace (sp50) :=
  propLogic3 _ _ fact1368 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : TopologyByExample.ArcConnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : LocallyConnectedSpace (sp50) :=
  propLogic4 _ _ fact427 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic32 _ _ fact429 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact1372 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  have _h2774 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact1374 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h2779 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

private theorem fact1377 : ¬(Subsingleton (sp50)) :=
  propLogic1 _ _ fact1374 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic48 _ _ _ fact1368 fact1377 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic32 _ _ fact407 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(DiscreteTopology (sp50)) :=
  propLogic0 _ _ fact1379 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic9 _ _ _ fact1369 fact1380 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic1 _ _ fact1362 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h2794 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  have _h2797 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic32 _ _ fact448 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space :=
    TopologyByExample.KModifiedHewittBernsteinTPD.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic105 _ _ fact1386 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(CompactSpace (sp50)) :=
  propLogic32 _ _ fact452 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(ParacompactSpace (sp50)) :=
  propLogic13 _ _ fact454 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : T0Space (sp52) :=
  propLogic105 _ _ fact458 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : T1Space (sp52) :=
  propLogic105 _ _ fact457 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : T2Space (sp52) :=
  propLogic4 _ _ fact463 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : T25Space (sp52) :=
  propLogic105 _ _ fact462 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : TopologyByExample.FunctionallyHausdorffSpace (sp52) :=
  propLogic105 _ _ fact461 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(RegularSpace (sp52)) :=
  propLogic32 _ _ fact467 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic107 _ _ fact469 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(NormalSpace (sp52)) :=
  propLogic32 _ _ fact472 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic32 _ _ fact474 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic13 _ _ fact476 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : PreconnectedSpace (sp52) :=
  propLogic3 _ _ fact1400 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : TopologyByExample.ArcConnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : LocallyConnectedSpace (sp52) :=
  propLogic4 _ _ fact482 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic32 _ _ fact486 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact1404 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  have _h2840 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1406 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h2845 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

private theorem fact1409 : ¬(Subsingleton (sp52)) :=
  propLogic1 _ _ fact1406 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic48 _ _ _ fact1400 fact1409 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic32 _ _ fact484 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact1411 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic9 _ _ _ fact1401 fact1412 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact1413 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(ZeroDimensionalSpace (sp52)) :=
  have _h2860 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  have _h2863 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic32 _ _ fact505 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.IrregularLatticeBernsteinSpace :=
    TopologyByExample.IrregularLatticeBernsteinSpace.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic105 _ _ fact1418 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(CompactSpace (sp52)) :=
  propLogic32 _ _ fact509 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(ParacompactSpace (sp52)) :=
  propLogic13 _ _ fact511 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : T0Space (sp49) :=
  propLogic137 _ _ _ Shared03.fact1216 Shared01.fact657 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : T1Space (sp49) :=
  propLogic137 _ _ _ Shared03.fact1200 Shared02.fact382 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : T2Space (sp49) :=
  propLogic137 _ _ _ Shared03.fact1199 Shared02.fact381 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : T25Space (sp49) :=
  propLogic137 _ _ _ Shared03.fact1198 Shared00.fact270 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic68 _ _ _ fact207 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(RegularSpace (sp49)) :=
  propLogic68 _ _ _ fact203 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic68 _ _ _ fact210 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(NormalSpace (sp49)) :=
  propLogic68 _ _ _ fact213 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic93 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

private theorem condition1432 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := by
  have h2894 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := inferInstance
  exact h2894

private theorem condition1433 : Nonempty TopologyByExample.ContinuumCube := by
  have h2896 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h2896

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(PreconnectedSpace (sp49)) :=
  have _h2895 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  have _h2897 : Nonempty TopologyByExample.ContinuumCube := condition1433
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h2900 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  have _h2901 : Nonempty TopologyByExample.ContinuumCube := condition1433
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1435 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : LocallyConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared03.fact1212 Shared02.fact392 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : LocallyPathConnectedSpace (sp49) :=
  propLogic137 _ _ _ Shared03.fact1205 Shared02.fact391
    («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : TopologyByExample.LocallyArcConnectedSpace (sp49) :=
  propLogic137 _ _ _ fact238 Shared02.fact390 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1434 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic12 _ _ _ fact1423 fact1441 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h2918 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  have _h2919 : Nonempty TopologyByExample.ContinuumCube := condition1433
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic93 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(DiscreteTopology (sp49)) :=
  propLogic93 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic93 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space :=
    TopologyByExample.KModifiedHewittCorkscrew.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic137 _ _ _ fact1451 Shared00.fact248 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(CompactSpace (sp49)) :=
  propLogic68 _ _ _ fact247 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(ParacompactSpace (sp49)) :=
  propLogic68 _ _ _ fact249 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : T0Space (sp53) :=
  propLogic105 _ _ Shared03.fact1216 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : T1Space (sp53) :=
  propLogic105 _ _ Shared03.fact1200 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : T2Space (sp53) :=
  propLogic4 _ _ Shared03.fact1199 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : T25Space (sp53) :=
  propLogic105 _ _ Shared03.fact1198 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic107 _ _ fact207 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(RegularSpace (sp53)) :=
  propLogic32 _ _ fact203 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(CompletelyRegularSpace (sp53)) :=
  propLogic107 _ _ fact210 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(NormalSpace (sp53)) :=
  propLogic32 _ _ fact213 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic32 _ _ fact215 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic13 _ _ fact217 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : TopologyByExample.PathPreconnectedSpace (sp53) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : PreconnectedSpace (sp53) :=
  propLogic3 _ _ fact1465 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : TopologyByExample.ArcConnectedSpace (sp53) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : LocallyConnectedSpace (sp53) :=
  propLogic4 _ _ Shared03.fact1212 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : LocallyPathConnectedSpace (sp53) :=
  propLogic18 _ _ Shared03.fact1205 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : TopologyByExample.LocallyArcConnectedSpace (sp53) :=
  propLogic18 _ _ fact238 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  have _h2974 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1471 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h2979 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic32 _ _ fact204 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(DiscreteTopology (sp53)) :=
  propLogic0 _ _ fact1474 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic10 _ _ _ fact1469 fact1475 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic9 _ _ _ fact1466 fact1475 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic1 _ _ fact1459 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(ZeroDimensionalSpace (sp53)) :=
  have _h2992 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  have _h2995 : Nonempty TopologyByExample.KModifiedHewittCorkscrew.Space := condition1432
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic32 _ _ fact243 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic105 _ _ fact1451 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(CompactSpace (sp53)) :=
  propLogic32 _ _ fact247 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(ParacompactSpace (sp53)) :=
  propLogic13 _ _ fact249 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(T0Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact694
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(T1Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact695
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(T2Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact696
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(T25Space (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact700
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact678
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(RegularSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact690
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact673
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : NormalSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact469 Shared01.fact686
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared01.fact672
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : PreconnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact439 Shared01.fact674
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact438 Shared01.fact688
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : TopologyByExample.ArcConnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact1220 Shared01.fact666
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : LocallyConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact420 Shared01.fact683
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : LocallyPathConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact419 Shared01.fact684
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : TopologyByExample.LocallyArcConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact418 Shared01.fact682
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h3038 : Nontrivial TopologyByExample.LongLine := condition1301
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact439 Shared01.fact674
    Shared01.fact681 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact1501 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(DiscreteTopology (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact449 Shared01.fact676
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(CompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(ParacompactSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact679 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem condition1515 : Nonempty TopologyByExample.IntegerBroom := by
  have h3067 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h3067

private theorem condition1516 : Nonempty TopologyByExample.InterlockingInterval := by
  have h3069 : Nonempty TopologyByExample.InterlockingInterval := inferInstance
  exact h3069

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(T0Space (sp59)) :=
  have _h3068 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3070 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic97 _ _ _ Shared01.fact167 («conditional_rule.product-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(T1Space (sp59)) :=
  have _h3073 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3074 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(T2Space (sp59)) :=
  have _h3077 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3078 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(T25Space (sp59)) :=
  have _h3081 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3082 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h3085 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3086 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(RegularSpace (sp59)) :=
  have _h3089 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3090 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(CompletelyRegularSpace (sp59)) :=
  have _h3093 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3094 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(NormalSpace (sp59)) :=
  have _h3097 : Nonempty TopologyByExample.IntegerBroom := condition1515
  propLogic28 _ _ Shared00.fact481 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(CompletelyNormalSpace (sp59)) :=
  have _h3100 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h3103 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : PreconnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact530 Shared01.fact163 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact529 Shared01.fact162 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic130 _ _ _ _ Shared02.fact528 Shared01.fact156 Shared01.fact170
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(LocallyConnectedSpace (sp59)) :=
  have _h3112 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3113 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(LocallyPathConnectedSpace (sp59)) :=
  have _h3116 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3117 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1531 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic167 _ _ _ Shared02.fact517 Shared00.fact485
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1533 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : TopologyByExample.StronglyConnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared02.fact536 Shared00.fact470 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h3128 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3129 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h3132 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3133 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h3136 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3137 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h3140 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3141 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h3144 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3145 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(DiscreteTopology (sp59)) :=
  have _h3148 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h3151 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3152 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h3155 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3156 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic100 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic99 _ _ _ _ _ Shared02.fact522 Shared00.fact476
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(CompactSpace (sp59)) :=
  have _h3161 : Nonempty TopologyByExample.IntegerBroom := condition1515
  have _h3162 : Nonempty TopologyByExample.InterlockingInterval := condition1516
  propLogic97 _ _ _ Shared00.fact465 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(ParacompactSpace (sp59)) :=
  have _h3165 : Nonempty TopologyByExample.IntegerBroom := condition1515
  propLogic28 _ _ Shared00.fact482 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact741 Shared03.fact1216
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : T1Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact735 Shared03.fact1200
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : T2Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact734 Shared03.fact1199
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : T25Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact274 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(RegularSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(NormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact261 Shared03.fact1204
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : TopologyByExample.PathPreconnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact240 Shared03.fact1206
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : TopologyByExample.ArcConnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact241 Shared03.fact1207
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h3200 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact261 Shared03.fact1204
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact1563 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : TopologyByExample.StronglyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared03.fact720 Shared03.fact1203
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact262 fact1451
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(CompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(ParacompactSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact1202 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1577 : Nonempty (WithTopology Bool ⊤) := by
  have h3230 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h3230
  have h3229 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h3230
    exact (inferInstance))
  exact h3229

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(T0Space (sp78)) :=
  have _h3231 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3232 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(T1Space (sp78)) :=
  have _h3235 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3236 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(T2Space (sp78)) :=
  have _h3239 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3240 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(T25Space (sp78)) :=
  have _h3243 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3244 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  have _h3247 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3248 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(RegularSpace (sp78)) :=
  have _h3251 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3252 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared02.fact807 («conditional_rule.product-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(CompletelyRegularSpace (sp78)) :=
  have _h3255 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3256 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared02.fact808 («conditional_rule.product-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(NormalSpace (sp78)) :=
  have _h3259 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared02.fact809 («conditional_rule.product-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(CompletelyNormalSpace (sp78)) :=
  have _h3262 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared02.fact810 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(PerfectlyNormalSpace (sp78)) :=
  have _h3265 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared01.fact492 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : PreconnectedSpace (sp78) :=
  propLogic49 _ _ _ Shared03.fact615 Shared02.fact820 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologyByExample.PathPreconnectedSpace (sp78)) :=
  have _h3270 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3271 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared01.fact491 («conditional_rule.product-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic0 _ _ fact1589 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : LocallyConnectedSpace (sp78) :=
  propLogic49 _ _ _ Shared03.fact631 Shared02.fact826 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(LocallyPathConnectedSpace (sp78)) :=
  have _h3278 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3279 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared02.fact828 («conditional_rule.product-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp78)) :=
  propLogic0 _ _ fact1592 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic194 _ _ _ Shared03.fact597 Shared02.fact822
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact1594 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : TopologyByExample.StronglyConnectedSpace (sp78) :=
  propLogic49 _ _ _ Shared03.fact624 Shared01.fact494 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  have _h3290 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3291 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(TotallyDisconnectedSpace (sp78)) :=
  have _h3294 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3295 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(TotallySeparatedSpace (sp78)) :=
  have _h3298 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3299 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(ZeroDimensionalSpace (sp78)) :=
  have _h3302 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3303 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared01.fact498 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  have _h3306 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3307 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(DiscreteTopology (sp78)) :=
  have _h3310 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  have _h3313 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3314 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  have _h3317 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3318 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared01.fact481
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(CompactSpace (sp78)) :=
  have _h3323 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h3324 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic93 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(ParacompactSpace (sp78)) :=
  have _h3327 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : T0Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact839 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(T1Space (sp20)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact841
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(T2Space (sp20)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact842
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(T25Space (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(RegularSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(NormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : PreconnectedSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact820 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : LocallyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact826 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic8 _ _ _ fact1621 fact1619 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic175 _ _ _ _ fact1609 fact1624 fact1616 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp20))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact494 Shared02.fact838
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact844
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(DiscreteTopology (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact481 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(CompactSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(ParacompactSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact818 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : T0Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact330 Shared03.fact1216
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : T1Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact329 Shared03.fact1200
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : T2Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact356 Shared03.fact1199
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : T25Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact355 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(RegularSpace (sp19)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(NormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : PreconnectedSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact337 Shared03.fact1204
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : LocallyConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact336 Shared03.fact1212
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h3422 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact337 Shared03.fact1204
    Shared02.fact347 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact1654 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : TopologyByExample.StronglyConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact331 Shared03.fact1203
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 fact230
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(DiscreteTopology (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact343 fact1451
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(CompactSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(ParacompactSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact1202 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : T0Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact219 Shared03.fact1216
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : T1Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact209 Shared03.fact1200
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : T2Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact187 Shared03.fact1199
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : T25Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact223 Shared03.fact1198
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(RegularSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact203 Shared03.fact1204
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact188 Shared03.fact1206
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : TopologyByExample.ArcConnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact189 Shared03.fact1207
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : LocallyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact197 Shared03.fact1212
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h3483 : Nontrivial TopologyByExample.KModifiedHewittCorkscrew.Space := condition226
  propLogic69 _ _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact203 Shared03.fact1204
    Shared03.fact212 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact1684 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : TopologyByExample.StronglyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact191 Shared03.fact1203
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact204 fact1451
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared03.fact1202 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic38 _ _ _ fact238 fact205 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KModifiedHewittCorkscrew.Space) :=
  propLogic1 _ _ fact1698 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : T0Space (sp8) :=
  propLogic72 _ _ _ _ _ fact752 fact333 Shared03.fact512 fact334 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : T1Space (sp8) :=
  propLogic72 _ _ _ _ _ fact752 fact333 Shared03.fact513 fact336 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : T2Space (sp8) :=
  propLogic72 _ _ _ _ _ fact752 fact333 Shared03.fact490 fact338 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : T25Space (sp8) :=
  propLogic72 _ _ _ _ _ fact752 fact333 Shared03.fact514 fact340 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : TopologyByExample.FunctionallyHausdorffSpace (sp8) :=
  propLogic70 _ _ _ _ _ fact752 fact333 Shared03.fact506 fact342
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IrregularLattice)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(RegularSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact486 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 Shared03.fact495
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(NormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact497 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 Shared03.fact498
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact511 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(PreconnectedSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 fact764 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 fact766 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 fact768 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact508
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact510
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IrregularLattice)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact507
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IrregularLattice)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic0 _ _ fact1710 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact1716 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 fact763 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : TopologyByExample.TotallyPathDisconnectedSpace (sp8) :=
  propLogic72 _ _ _ _ _ fact752 fact333 Shared03.fact509 fact355
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IrregularLattice))
    (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic74 _ _ _ _ _ fact752 fact333 fact378 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic74 _ _ _ _ _ fact752 fact333 fact380 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact496 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic74 _ _ _ _ _ fact752 fact333 fact384 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(DiscreteTopology (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 Shared03.fact505 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact487 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 Shared03.fact488
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IrregularLattice)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic70 _ _ _ _ _ fact752 fact333 Shared03.fact501 fact864
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IrregularLattice)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(CompactSpace (sp8)) :=
  propLogic114 _ _ _ _ _ fact752 fact333 Shared03.fact484 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(ParacompactSpace (sp8)) :=
  propLogic73 _ _ _ _ _ fact752 fact333 Shared03.fact503 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.IrregularLattice)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : T0Space (sp51) :=
  propLogic178 _ _ Shared02.fact575 Shared02.fact575 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : T1Space (sp51) :=
  propLogic178 _ _ Shared02.fact574 Shared02.fact574 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : T2Space (sp51) :=
  propLogic178 _ _ Shared02.fact573 Shared02.fact573 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : T25Space (sp51) :=
  propLogic178 _ _ Shared02.fact591 Shared02.fact591 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic178 _ _ Shared02.fact576 Shared02.fact576 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : RegularSpace (sp51) :=
  propLogic178 _ _ Shared02.fact587 Shared02.fact587 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : CompletelyRegularSpace (sp51) :=
  propLogic178 _ _ Shared02.fact569 Shared02.fact569 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : NormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact567 Shared02.fact567 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : CompletelyNormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact566 Shared02.fact566 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : PerfectlyNormalSpace (sp51) :=
  propLogic178 _ _ Shared02.fact565 Shared02.fact565 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

private theorem condition1740 : Nonempty TopologyByExample.KnasterBingHBouquet := by
  have h3596 : Nonempty TopologyByExample.KnasterBingHBouquet := inferInstance
  exact h3596

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(PreconnectedSpace (sp51)) :=
  have _h3597 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  have _h3598 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  have _h3601 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  have _h3602 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact1742 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact583 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact582 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact580 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact1741 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1747 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h3617 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  have _h3618 : Nonempty TopologyByExample.KnasterBingHBouquet := condition1740
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : TopologyByExample.TotallyPathDisconnectedSpace (sp51) :=
  propLogic178 _ _ Shared02.fact581 Shared02.fact581
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact588 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact590 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact592 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact589 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(DiscreteTopology (sp51)) :=
  propLogic179 _ _ Shared02.fact560 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact559 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact564 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic178 _ _ Shared02.fact572 Shared02.fact572 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(CompactSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact563 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(ParacompactSpace (sp51)) :=
  propLogic179 _ _ Shared02.fact558 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y := (TopologyByExample.KnasterBingHBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact357 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : T0Space (sp72) :=
  propLogic178 _ _ Shared02.fact839 Shared02.fact839 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : T1Space (sp72) :=
  propLogic178 _ _ Shared02.fact799 Shared02.fact799 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : T2Space (sp72) :=
  propLogic178 _ _ Shared02.fact798 Shared02.fact798 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(T25Space (sp72)) :=
  propLogic179 _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(RegularSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(CompletelyRegularSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(NormalSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(CompletelyNormalSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(PreconnectedSpace (sp72)) :=
  have _h3665 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h3666 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h3669 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h3670 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact1773 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : LocallyConnectedSpace (sp72) :=
  propLogic178 _ _ Shared02.fact826 Shared02.fact826 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(LocallyPathConnectedSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact1772 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic8 _ _ _ fact1775 fact1773 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h3685 : Nonempty TopologyByExample.KirchSpace := condition1067
  have _h3686 : Nonempty TopologyByExample.KirchSpace := condition1067
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : TopologyByExample.TotallyPathDisconnectedSpace (sp72) :=
  propLogic178 _ _ Shared02.fact800 Shared02.fact800
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic179 _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(DiscreteTopology (sp72)) :=
  propLogic179 _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic178 _ _ Shared01.fact481 Shared01.fact481 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(CompactSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(ParacompactSpace (sp72)) :=
  propLogic179 _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : T0Space (sp73) :=
  propLogic138 _ _ _ Shared01.fact860 fact398 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : T1Space (sp73) :=
  propLogic138 _ _ _ Shared01.fact828 fact397 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : T2Space (sp73) :=
  propLogic138 _ _ _ Shared01.fact827 fact402 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : T25Space (sp73) :=
  propLogic138 _ _ _ Shared01.fact875 fact401 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic97 _ _ _ fact410 («conditional_rule.sum-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(RegularSpace (sp73)) :=
  propLogic97 _ _ _ fact406 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic97 _ _ _ fact413 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(NormalSpace (sp73)) :=
  propLogic97 _ _ _ fact416 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic97 _ _ _ fact418 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic97 _ _ _ fact420 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

private theorem condition1802 : Nonempty Bool := by
  have h3732 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3732
  have h3731 : Nonempty Bool := (by
    let X := Bool
    let h_nontrivial := h3732
    exact (inferInstance))
  exact h3731

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(PreconnectedSpace (sp73)) :=
  have _h3733 : Nonempty Bool := condition1802
  have _h3734 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h3737 : Nonempty Bool := condition1802
  have _h3738 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact1804 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : LocallyConnectedSpace (sp73) :=
  propLogic138 _ _ _ Shared00.fact281 fact427 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(LocallyPathConnectedSpace (sp73)) :=
  propLogic97 _ _ _ fact429 («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic97 _ _ _ fact431 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact1803 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic8 _ _ _ fact1806 fact1804 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h3753 : Nonempty Bool := condition1802
  have _h3754 : Nonempty TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition422
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : TopologyByExample.TotallyPathDisconnectedSpace (sp73) :=
  propLogic138 _ _ _ Shared01.fact870 fact396 («conditional_rule.sum-totally-path-disconnected» (X
    := (Bool)) (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic97 _ _ _ fact438 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic97 _ _ _ fact440 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic97 _ _ _ fact442 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic97 _ _ _ fact444 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(DiscreteTopology (sp73)) :=
  propLogic97 _ _ _ fact408 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic97 _ _ _ fact407 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic97 _ _ _ fact448 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared00.fact277 fact1386 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(CompactSpace (sp73)) :=
  propLogic97 _ _ _ fact452 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(ParacompactSpace (sp73)) :=
  propLogic97 _ _ _ fact454 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : T0Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact860 fact458 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : T1Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact828 fact457 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : T2Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact827 fact463 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : T25Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact875 fact462 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : TopologyByExample.FunctionallyHausdorffSpace (sp76) :=
  propLogic138 _ _ _ Shared01.fact848 fact461 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Bool)) (Y := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(RegularSpace (sp76)) :=
  propLogic97 _ _ _ fact467 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(CompletelyRegularSpace (sp76)) :=
  propLogic97 _ _ _ fact469 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(NormalSpace (sp76)) :=
  propLogic97 _ _ _ fact472 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(CompletelyNormalSpace (sp76)) :=
  propLogic97 _ _ _ fact474 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic97 _ _ _ fact476 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(PreconnectedSpace (sp76)) :=
  have _h3799 : Nonempty Bool := condition1802
  have _h3800 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TopologyByExample.PathPreconnectedSpace (sp76)) :=
  have _h3803 : Nonempty Bool := condition1802
  have _h3804 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact1834 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : LocallyConnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact281 fact482 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(LocallyPathConnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact486 («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact488 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic0 _ _ fact1833 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic8 _ _ _ fact1836 fact1834 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h3819 : Nonempty Bool := condition1802
  have _h3820 : Nonempty TopologyByExample.IrregularLatticeBernsteinSpace := condition478
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : TopologyByExample.TotallyPathDisconnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared01.fact870 fact456 («conditional_rule.sum-totally-path-disconnected» (X
    := (Bool)) (Y := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact495 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic97 _ _ _ fact497 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic97 _ _ _ fact499 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic97 _ _ _ fact501 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(DiscreteTopology (sp76)) :=
  propLogic97 _ _ _ fact485 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic97 _ _ _ fact484 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic97 _ _ _ fact505 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact277 fact1418 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(CompactSpace (sp76)) :=
  propLogic97 _ _ _ fact509 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(ParacompactSpace (sp76)) :=
  propLogic97 _ _ _ fact511 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : T0Space (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact122 fact398
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : T1Space (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact110 fact397
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : T2Space (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact108 fact402
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : T25Space (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact133 fact401
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact513 fact410
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(RegularSpace (sp17)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact513 fact406 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact513 fact413
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(NormalSpace (sp17)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact513 fact416 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact513 fact418
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact513 fact420
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : PreconnectedSpace (sp17) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact113 fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : LocallyConnectedSpace (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact123 fact427
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h3877 : Nontrivial TopologyByExample.KModifiedHewittBernsteinTPD.Space := condition604
  propLogic69 _ _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact113 fact437 Shared02.fact124
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact1869 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : TopologyByExample.TotallyPathDisconnectedSpace (sp17) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact93 fact396
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(DiscreteTopology (sp17)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact513 fact407 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact115 fact1386
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(CompactSpace (sp17)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact513 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(ParacompactSpace (sp17)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact513 fact454 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) :=
  propLogic85 _ _ _ _ fact463 fact482 fact560 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.IrregularLatticeBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) :=
  propLogic85 _ _ _ _ fact402 fact427 fact409 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : T0Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact512 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : T1Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact513 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : T2Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact490 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : T25Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact514 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : TopologyByExample.FunctionallyHausdorffSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact506 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.IrregularLattice)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(RegularSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(CompletelyRegularSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(NormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact497 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(CompletelyNormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact498 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(PerfectlyNormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

private theorem condition1895 : Nonempty ℚ := by
  have h3931 : Nonempty ℚ := inferInstance
  exact h3931

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(PreconnectedSpace (sp79)) :=
  have _h3930 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h3932 : Nonempty ℚ := condition1895
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IrregularLattice))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologyByExample.PathPreconnectedSpace (sp79)) :=
  have _h3935 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h3936 : Nonempty ℚ := condition1895
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(TopologyByExample.ArcConnectedSpace (sp79)) :=
  propLogic0 _ _ fact1897 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(LocallyConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(LocallyPathConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact510 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact507 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologyByExample.BiconnectedSpace (sp79)) :=
  propLogic0 _ _ fact1896 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.HasDispersionPoint (sp79)) :=
  propLogic1 _ _ fact1902 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.StronglyConnectedSpace (sp79)) :=
  have _h3951 : Nonempty TopologyByExample.IrregularLattice := condition356
  have _h3952 : Nonempty ℚ := condition1895
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : TopologyByExample.TotallyPathDisconnectedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact509 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.IrregularLattice))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : TotallyDisconnectedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact494 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : TotallySeparatedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact489 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(ZeroDimensionalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact496 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TopologyByExample.ScatteredSpace (sp79)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(DiscreteTopology (sp79)) :=
  propLogic100 _ _ _ Shared03.fact505 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(TopologicalSpace.MetrizableSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact487 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact488 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : TopologyByExample.CountablyMetacompactSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact501 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(CompactSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(ParacompactSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact503 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.IrregularLattice) :=
  propLogic8 _ _ _ Shared03.fact492 fact763 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.IrregularLattice) :=
  propLogic1 _ _ fact1916 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.IrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : TopologyByExample.ScatteredSpace
    TopologyByExample.KhalimskySequenceInterval :=
    TopologyByExample.KhalimskySequenceInterval.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : T0Space TopologyByExample.KhalimskySequenceInterval :=
  propLogic4 _ _ fact1918 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : T0Space (sp61) :=
  propLogic105 _ _ fact1919 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : PreconnectedSpace TopologyByExample.KhalimskySequenceInterval :=
    TopologyByExample.KhalimskySequenceInterval.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
    TopologyByExample.KhalimskySequenceInterval.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(LocallyConnectedSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic212 _ _ _ _ fact1921 fact1918 fact1922 (fun _ _ _ ↦
    «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(DiscreteTopology TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1923 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TotallyDisconnectedSpace TopologyByExample.KhalimskySequenceInterval)
    :=
  propLogic9 _ _ _ fact1921 fact1924 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(T1Space TopologyByExample.KhalimskySequenceInterval) :=
  propLogic11 _ _ _ fact1918 fact1925 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(T1Space (sp61)) :=
  propLogic107 _ _ fact1926 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ParacompactSpace TopologyByExample.KhalimskySequenceInterval :=
    TopologyByExample.KhalimskySequenceInterval.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(NormalSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic237 _ _ _ _ _ fact1928 fact1921 fact1918 fact1922 (fun _ _ _ _ ↦
    «conditional_rule.normal-paracompact-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(T2Space TopologyByExample.KhalimskySequenceInterval) :=
  propLogic27 _ _ _ fact1928 fact1929 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(T2Space (sp61)) :=
  propLogic32 _ _ fact1930 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(T25Space TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1930 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(T25Space (sp61)) :=
  propLogic107 _ _ fact1932 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1932 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic107 _ _ fact1934 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(RegularSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic27 _ _ _ fact1928 fact1929 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(RegularSpace (sp61)) :=
  propLogic32 _ _ fact1936 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(CompletelyRegularSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1936 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic107 _ _ fact1938 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(NormalSpace (sp61)) :=
  propLogic32 _ _ fact1929 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(CompletelyNormalSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic238 _ _ _ _ fact1921 fact1918 fact1922 (fun _ _ _ ↦
    «conditional_rule.completely-normal-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic32 _ _ fact1941 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(PerfectlyNormalSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1941 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic13 _ _ fact1943 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : TopologyByExample.PathPreconnectedSpace (sp61) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : PreconnectedSpace (sp61) :=
  propLogic3 _ _ fact1945 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : TopologyByExample.ArcConnectedSpace (sp61) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic32 _ _ fact1923 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1923 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic32 _ _ fact1949 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact1950 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1952 : Nonempty TopologyByExample.KhalimskySequenceInterval := by
  have h4041 : Nonempty TopologyByExample.KhalimskySequenceInterval := inferInstance
  exact h4041

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  have _h4042 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact1953 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h4047 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic1 _ _ fact1927 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic1 _ _ fact1927 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic1 _ _ fact1931 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(ZeroDimensionalSpace (sp61)) :=
  have _h4056 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  have _h4059 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1930 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic32 _ _ fact1961 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(DiscreteTopology (sp61)) :=
  propLogic0 _ _ fact1962 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1961 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic32 _ _ fact1964 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

private theorem fact1966 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.KhalimskySequenceInterval :=
  propLogic3 _ _ fact1928 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KhalimskySequenceInterval :=
  propLogic3 _ _ fact1966 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic105 _ _ fact1967 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(CompactSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic238 _ _ _ _ fact1921 fact1918 fact1922 (fun _ _ _ ↦
    «conditional_rule.compact-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(CompactSpace (sp61)) :=
  propLogic32 _ _ fact1969 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ParacompactSpace (sp61) :=
  propLogic14 _ _ fact1928 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : T0Space (sp58) :=
  propLogic137 _ _ _ Shared03.fact533 Shared03.fact941 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(T1Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(T2Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(T25Space (sp58)) :=
  propLogic68 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(RegularSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(NormalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition1982 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h4105 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h4105

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(PreconnectedSpace (sp58)) :=
  have _h4104 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4106 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1982
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h4109 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4110 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1982
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact1984 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : LocallyConnectedSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact545 Shared03.fact417 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic93 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic0 _ _ fact1983 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic8 _ _ _ fact1986 fact1984 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h4125 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4126 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1982
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic93 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(DiscreteTopology (sp58)) :=
  propLogic68 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact537 Shared03.fact445
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(CompactSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ParacompactSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact523 Shared02.fact504 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : T0Space (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact533 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(T1Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(T2Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(T25Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(RegularSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(NormalSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : PreconnectedSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact524 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact546 Shared03.fact455
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : LocallyConnectedSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact545 Shared03.fact417
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition2019 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h4183 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h4183

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h4184 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition2019
  propLogic110 _ _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact524 Shared03.fact437
    Shared03.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact2020 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(DiscreteTopology (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact537 Shared03.fact445
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(CompactSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ParacompactSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact539 Shared03.fact408 Shared03.fact523 Shared02.fact504
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : T0Space (sp9) :=
  propLogic105 _ _ fact2003 («conditional_rule.uniform-cone-t0» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(T1Space (sp9)) :=
  propLogic107 _ _ fact2004 («conditional_rule.uniform-cone-t1» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(T2Space (sp9)) :=
  propLogic32 _ _ fact2005 («conditional_rule.uniform-cone-t2-reflection» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(T25Space (sp9)) :=
  propLogic107 _ _ fact2006 («conditional_rule.uniform-cone-urysohn» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic107 _ _ fact2007 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(RegularSpace (sp9)) :=
  propLogic32 _ _ fact2008 («conditional_rule.uniform-cone-regular-reflection» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic107 _ _ fact2009 («conditional_rule.uniform-cone-completely-regular» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(NormalSpace (sp9)) :=
  propLogic32 _ _ fact2010 («conditional_rule.uniform-cone-normal-reflection» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic32 _ _ fact2011 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic13 _ _ fact2012 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : PreconnectedSpace (sp9) :=
  propLogic3 _ _ fact2044 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : TopologyByExample.ArcConnectedSpace (sp9) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : LocallyConnectedSpace (sp9) :=
  propLogic4 _ _ fact2016 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic32 _ _ fact2017 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic0 _ _ fact2048 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp9)))

private theorem condition2050 : Nonempty (sp30) := by
  have h4245 : Nonempty (sp30) := inferInstance
  exact h4245

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h4246 : Nonempty (sp30) := condition2050
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact2051 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  have _h4251 : Nonempty (sp30) := condition2050
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic1 _ _ fact2035 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic1 _ _ fact2035 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic1 _ _ fact2036 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(ZeroDimensionalSpace (sp9)) :=
  have _h4260 : Nonempty (sp30) := condition2050
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  have _h4263 : Nonempty (sp30) := condition2050
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic32 _ _ fact2029 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(DiscreteTopology (sp9)) :=
  propLogic0 _ _ fact2059 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic32 _ _ fact2030 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic105 _ _ fact2031 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(CompactSpace (sp9)) :=
  propLogic32 _ _ fact2032 («conditional_rule.uniform-cone-compact-reflection» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ParacompactSpace (sp9) :=
  propLogic14 _ _ fact2033 («conditional_rule.uniform-cone-paracompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(T0Space (sp63)) :=
  propLogic47 _ _ Shared03.fact539 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(T0Space (sp29)) :=
  propLogic93 _ _ _ fact2065 («conditional_rule.sum-t0» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(T1Space (sp63)) :=
  propLogic1 _ _ fact2065 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(T1Space (sp29)) :=
  propLogic93 _ _ _ fact2067 («conditional_rule.sum-t1» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp63)))

private theorem fact2069 : TopologyByExample.LocallyRelativelyCompactSpace
    TopologyByExample.KhalimskyLine :=
    TopologyByExample.KhalimskyLine.locallyRelativelyCompactSpace

private theorem fact2070 : WeaklyLocallyCompactSpace TopologyByExample.KhalimskyLine :=
  propLogic4 _ _ fact2069 (fun _ ↦
    «conditional_rule.locally-relatively-compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact2071 : WeaklyLocallyCompactSpace (sp63) :=
  propLogic45 _ _ _ Shared03.fact539 fact2070
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(RegularSpace (sp63)) :=
  propLogic46 _ _ _ Shared03.fact539 Shared03.fact548
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(T2Space (sp63)) :=
  propLogic39 _ _ _ fact2071 fact2072 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(T2Space (sp29)) :=
  propLogic93 _ _ _ fact2073 («conditional_rule.sum-t2» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(T25Space (sp63)) :=
  propLogic1 _ _ fact2073 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(T25Space (sp29)) :=
  propLogic93 _ _ _ fact2075 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic0 _ _ fact2075 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic93 _ _ _ fact2077 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(RegularSpace (sp29)) :=
  propLogic93 _ _ _ fact2072 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic44 _ _ _ Shared03.fact539 Shared03.fact535
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic93 _ _ _ fact2080 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(NormalSpace (sp63)) :=
  propLogic46 _ _ _ Shared03.fact539 Shared03.fact528
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(NormalSpace (sp29)) :=
  propLogic93 _ _ _ fact2082 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic44 _ _ _ Shared03.fact539 Shared03.fact532
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic93 _ _ _ fact2084 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic46 _ _ _ Shared03.fact539 Shared03.fact547
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic93 _ _ _ fact2086 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

private theorem condition2088 : Nonempty (sp63) := by
  have h4323 : Nonempty (sp63) := inferInstance
  exact h4323

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(PreconnectedSpace (sp29)) :=
  have _h4322 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4324 : Nonempty (sp63) := condition2088
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  have _h4327 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4328 : Nonempty (sp63) := condition2088
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact2090 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : LocallyConnectedSpace (sp63) :=
  propLogic45 _ _ _ Shared03.fact539 Shared03.fact545
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : LocallyConnectedSpace (sp29) :=
  propLogic137 _ _ _ Shared03.fact545 fact2092 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : LocallyPathConnectedSpace (sp63) :=
  propLogic45 _ _ _ Shared03.fact539 Shared03.fact544
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : LocallyPathConnectedSpace (sp29) :=
  propLogic137 _ _ _ Shared03.fact544 fact2094 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic47 _ _ Shared03.fact539
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic93 _ _ _ fact2096 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic0 _ _ fact2089 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic8 _ _ _ fact2093 fact2090 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  have _h4349 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4350 : Nonempty (sp63) := condition2088
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic47 _ _ Shared03.fact539
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic93 _ _ _ fact2101 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic0 _ _ fact2101 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic93 _ _ _ fact2103 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic1 _ _ fact2073 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic93 _ _ _ fact2105 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic47 _ _ Shared03.fact539 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic93 _ _ _ fact2107 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic0 _ _ fact2065 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic93 _ _ _ fact2109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact2107 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(DiscreteTopology (sp29)) :=
  propLogic93 _ _ _ fact2111 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2072 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic93 _ _ _ fact2113 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2113 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic93 _ _ _ fact2115 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic43 _ _ _ Shared03.fact539 Shared03.fact537
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic137 _ _ _ Shared03.fact537 fact2117 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(CompactSpace (sp63)) :=
  propLogic44 _ _ _ Shared03.fact539 Shared03.fact522
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(CompactSpace (sp29)) :=
  propLogic93 _ _ _ fact2119 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ParacompactSpace (sp63) :=
  propLogic45 _ _ _ Shared03.fact539 Shared03.fact523
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ParacompactSpace (sp29) :=
  propLogic137 _ _ _ Shared03.fact523 fact2121 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : T0Space (sp39) :=
  propLogic138 _ _ _ Shared03.fact533 fact1177 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(T1Space (sp39)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(T2Space (sp39)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(T25Space (sp39)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(RegularSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(NormalSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

private theorem condition2133 : Nonempty (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) := by
  have h4418 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)) :=
    inferInstance
  exact h4418

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(PreconnectedSpace (sp39)) :=
  have _h4417 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4419 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)) :=
    condition2133
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h4422 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4423 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)) :=
    condition2133
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact2135 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : LocallyConnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact545 fact1195 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

private theorem fact2138 : LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic18 _ _ Shared03.fact544 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : LocallyPathConnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact544 fact2138 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact2134 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic8 _ _ _ fact2137 fact2135 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h4440 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4441 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)) :=
    condition2133
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

private theorem fact2148 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))) :=
  have _h4453 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic97 _ _ _ fact2148 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(DiscreteTopology (sp39)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact537 fact1212 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(CompactSpace (sp39)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

private theorem fact2155 : ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)) :=
  propLogic14 _ _ Shared03.fact523 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ParacompactSpace (sp39) :=
  propLogic138 _ _ _ Shared03.fact523 fact2155 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : PreconnectedSpace (sp63) :=
  propLogic43 _ _ _ Shared03.fact539 Shared03.fact524
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic45 _ _ _ Shared03.fact539 Shared03.fact546
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic44 _ _ _ Shared03.fact539 Shared03.fact519
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic24 _ _ Shared03.fact539 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact2160 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic47 _ _ Shared03.fact539
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : T0Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact533 fact1177
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(T1Space (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact550 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(T2Space (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact529 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(T25Space (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(RegularSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(NormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact528 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : PreconnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact524 fact1191
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact546 fact1190
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : LocallyConnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact545 fact1195
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : LocallyPathConnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact544 fact2138
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1176 fact1199
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic8 _ _ _ fact2174 fact2179 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic8 _ _ _ fact2176 fact2179 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1176 fact2148 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(DiscreteTopology (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact537 fact1212
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(CompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ParacompactSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1176 Shared03.fact523 fact2155
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(T0Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact694
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(T1Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact695
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(T2Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact696
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(T25Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact700
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact678
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(RegularSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact690
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact673
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : NormalSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact216 Shared01.fact686
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact672
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact689
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : PreconnectedSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact182 Shared01.fact674
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact181 Shared01.fact688
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : TopologyByExample.ArcConnectedSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact78 Shared01.fact666
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : LocallyConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact207 Shared01.fact683
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : LocallyPathConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact206 Shared01.fact684
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.LocallyArcConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared00.fact954 Shared01.fact682
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic196 _ _ _ fact2193 fact2201 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp28)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic8 _ _ _ fact2206 fact2210 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact698
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact697
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact699
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact701
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact692
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(DiscreteTopology (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact677
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact685
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact668
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact188 Shared01.fact676
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(CompactSpace (sp28)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ParacompactSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact679 Shared01.fact221 Shared01.fact687
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : T0Space (sp40) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact538 Shared03.fact533
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(T1Space (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(T2Space (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(T25Space (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(RegularSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(NormalSpace (sp40)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : PreconnectedSpace (sp40) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact530 Shared03.fact524
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact529 Shared03.fact546
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact2239 : ¬(TopologyByExample.UltraconnectedSpace (sp40)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared03.fact527
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic141 _ _ _ _ fact2234 fact2237 fact2239 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp40)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic175 _ _ _ _ fact2224 fact2240 fact2231 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp40))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : TopologyByExample.StronglyConnectedSpace (sp40) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact536 Shared03.fact526
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(DiscreteTopology (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact533 Shared03.fact537
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(CompactSpace (sp40)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ParacompactSpace (sp40) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact539 Shared02.fact545 Shared03.fact523
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : T0Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact533 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(T1Space (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(T2Space (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(T25Space (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(RegularSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(NormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : PreconnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact524 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact546 Shared02.fact833
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : LocallyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact545 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared02.fact829
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic8 _ _ _ fact2267 fact2268 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic175 _ _ _ _ fact2255 fact2270 fact2262 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp16))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : TopologyByExample.StronglyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact526 Shared02.fact838
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared02.fact837
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(DiscreteTopology (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07
