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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact687 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : CompletelyNormalSpace TopologyByExample.OmegaOneTailOmegaOne :=
    TopologyByExample.OmegaOneTailOmegaOne.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : NormalSpace TopologyByExample.OmegaOneTailOmegaOne :=
  propLogic4 _ _ fact1080 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : NormalSpace (sp40) :=
  propLogic178 _ _ fact1081 fact1081 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : CompletelyNormalSpace (sp40) :=
  propLogic178 _ _ fact1080 fact1080 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact699 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

private theorem condition1085 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := by
  have h2313 : Nonempty TopologyByExample.OmegaOneTailOmegaOne :=
    TopologyByExample.OmegaOneTailOmegaOne.nonempty
  exact h2313

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(PreconnectedSpace (sp40)) :=
  have _h2314 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2315 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  have _h2318 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2319 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact1087 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact692 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact697 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) :=
  propLogic0 _ _ Shared02.fact697 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic179 _ _ fact1091 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1086 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1093 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  have _h2336 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2337 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact707 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact706 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact708 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact710 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : TopologyByExample.ScatteredSpace (sp40) :=
  propLogic178 _ _ Shared02.fact701 Shared02.fact701 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(DiscreteTopology (sp40)) :=
  propLogic179 _ _ Shared02.fact693 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact682 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact683 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic178 _ _ Shared02.fact691 Shared02.fact691 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(CompactSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact679 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(ParacompactSpace (sp40)) :=
  propLogic179 _ _ Shared02.fact681 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : T0Space (sp49) :=
  propLogic5 _ _ _ Shared02.fact702 Shared03.fact1029 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(T1Space (sp49)) :=
  have _h2364 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2365 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact704 («conditional_rule.product-t1» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(T2Space (sp49)) :=
  have _h2368 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2369 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact705 («conditional_rule.product-t2» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(T25Space (sp49)) :=
  have _h2372 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2373 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact709 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  have _h2376 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2377 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact695 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(RegularSpace (sp49)) :=
  have _h2380 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2381 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact700 («conditional_rule.product-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(CompletelyRegularSpace (sp49)) :=
  have _h2384 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2385 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact687 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1114 : TopologyByExample.UltraconnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared02.fact684 Shared03.fact1039 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : NormalSpace (sp49) :=
  propLogic3 _ _ fact1114 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(CompletelyNormalSpace (sp49)) :=
  have _h2392 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic28 _ _ Shared03.fact1012 («conditional_rule.product-completely-normal-second-factor» (X
    := (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(PerfectlyNormalSpace (sp49)) :=
  have _h2395 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ Shared02.fact699 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : PreconnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared02.fact689 Shared03.fact1022 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : TopologyByExample.PathPreconnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared02.fact688 Shared03.fact1040 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : TopologyByExample.ScatteredSpace (sp49) :=
  propLogic5 _ _ _ Shared02.fact701 Shared03.fact1006 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.OmegaOneTailOmegaOne)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(DiscreteTopology (sp49)) :=
  have _h2406 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ Shared02.fact693 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1122 : ¬(Subsingleton (sp49)) :=
  propLogic1 _ _ fact1121 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic8 _ _ _ fact1120 fact1122 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(LocallyConnectedSpace (sp49)) :=
  have _h2411 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2412 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact692 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(LocallyPathConnectedSpace (sp49)) :=
  have _h2415 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2416 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact697 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1125 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic167 _ _ _ Shared02.fact694 Shared03.fact1008
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1127 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : TopologyByExample.StronglyConnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared02.fact685 Shared03.fact1021 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  have _h2427 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2428 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact707 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TotallyDisconnectedSpace (sp49)) :=
  have _h2431 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2432 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact706 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TotallySeparatedSpace (sp49)) :=
  have _h2435 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2436 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact708 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(ZeroDimensionalSpace (sp49)) :=
  have _h2439 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2440 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact710 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  have _h2443 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2444 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact682 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  have _h2447 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2448 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact683 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic172 _ _ _ _ _ Shared02.fact691 Shared03.fact1011
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(CompactSpace (sp49)) :=
  have _h2453 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  have _h2454 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic100 _ _ _ Shared02.fact679 («conditional_rule.product-compact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(ParacompactSpace (sp49)) :=
  have _h2457 : Nonempty TopologyByExample.PosetTwoZeros := condition969
  propLogic28 _ _ Shared02.fact681 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) :=
  propLogic8 _ _ _ Shared02.fact701 Shared02.fact694 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailOmegaOne) :=
  propLogic1 _ _ Shared02.fact678 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : T0Space (sp51) :=
  propLogic26 _ _ Shared02.fact702 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(T1Space (sp51)) :=
  have _h2466 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(T2Space (sp51)) :=
  have _h2469 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(T25Space (sp51)) :=
  propLogic1 _ _ fact1143 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic0 _ _ fact1144 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(RegularSpace (sp51)) :=
  have _h2476 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(CompletelyRegularSpace (sp51)) :=
  propLogic0 _ _ fact1146 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp51)))

private theorem fact1148 : TopologyByExample.UltraconnectedSpace (sp51) :=
  propLogic26 _ _ Shared02.fact684 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : NormalSpace (sp51) :=
  propLogic3 _ _ fact1148 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp51)))

private theorem fact1150 : PreirreducibleSpace (sp51) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) :=
  propLogic0 _ _ Shared02.fact697 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

private theorem fact1152 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp51)) :=
  propLogic23 _ _ fact1151 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic2 _ _ _ fact1150 fact1152 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(PerfectlyNormalSpace (sp51)) :=
  have _h2493 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : PreconnectedSpace (sp51) :=
  propLogic3 _ _ fact1155 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  have _h2500 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : LocallyPathConnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : LocallyConnectedSpace (sp51) :=
  propLogic3 _ _ fact1158 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  have _h2507 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic223 _ _ _ Shared02.fact689 Shared02.fact678
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic62 _ _ Shared02.fact706 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : TopologyByExample.StronglyConnectedSpace (sp51) :=
  propLogic4 _ _ fact1150 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic1 _ _ fact1142 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TotallyDisconnectedSpace (sp51)) :=
  have _h2518 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TotallySeparatedSpace (sp51)) :=
  have _h2521 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(ZeroDimensionalSpace (sp51)) :=
  have _h2524 : Nonempty TopologyByExample.OmegaOneTailOmegaOne := condition1085
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : TopologyByExample.ScatteredSpace (sp51) :=
  propLogic26 _ _ Shared02.fact701 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(DiscreteTopology (sp51)) :=
  propLogic0 _ _ fact1167 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic0 _ _ fact1143 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic0 _ _ fact1170 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp51)))

private theorem fact1172 : CountablyCompactSpace (sp51) :=
  propLogic26 _ _ Shared02.fact680 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

private theorem fact1173 : TopologyByExample.CountablyParacompactSpace (sp51) :=
  propLogic4 _ _ fact1172 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic3 _ _ fact1173 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(CompactSpace (sp51)) :=
  propLogic23 _ _ Shared02.fact679 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(ParacompactSpace (sp51)) :=
  propLogic10 _ _ _ fact1172 fact1175 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp51)))

private theorem condition1177 : Nonempty ℕ := by
  have h2547 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h2547
  have h2546 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h2547
    exact (inferInstance))
  exact h2546

private theorem condition1178 : Nonempty (ℕ × WithTopology Bool ⊤) := by
  have h2548 : Nonempty ℕ := condition1177
  let : Nonempty ℕ := h2548
  have h2549 : Nonempty (WithTopology Bool ⊤) := condition33
  let : Nonempty (WithTopology Bool ⊤) := h2549
  have h2545 : Nonempty (ℕ × WithTopology Bool ⊤) := inferInstance
  exact h2545

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(T0Space (sp65)) :=
  have _h2550 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2551 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact710 («conditional_rule.product-t0» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(T1Space (sp65)) :=
  have _h2554 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2555 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact711 («conditional_rule.product-t1» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(T2Space (sp65)) :=
  have _h2558 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2559 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact712 («conditional_rule.product-t2» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(T25Space (sp65)) :=
  have _h2562 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2563 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact716 («conditional_rule.product-urysohn» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  have _h2566 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2567 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact692 («conditional_rule.product-functionally-hausdorff» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(RegularSpace (sp65)) :=
  have _h2570 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2571 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(CompletelyRegularSpace (sp65)) :=
  have _h2574 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2575 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(NormalSpace (sp65)) :=
  have _h2578 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-second-factor» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(CompletelyNormalSpace (sp65)) :=
  have _h2581 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-second-factor» (X
    := (ℕ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(PerfectlyNormalSpace (sp65)) :=
  have _h2584 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (ℕ × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(PreconnectedSpace (sp65)) :=
  have _h2587 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2588 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact685 («conditional_rule.product-connected» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h2591 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2592 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact702 («conditional_rule.product-path-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1190 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(LocallyConnectedSpace (sp65)) :=
  have _h2597 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2598 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(LocallyPathConnectedSpace (sp65)) :=
  have _h2601 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2602 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1193 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic194 _ _ _ Shared03.fact709 Shared03.fact752
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1195 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h2611 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2612 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact708 («conditional_rule.product-strongly-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  have _h2615 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2616 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact714 («conditional_rule.product-totally-path-disconnected» (X := (ℕ
    × WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TotallyDisconnectedSpace (sp65)) :=
  have _h2619 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2620 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact713 («conditional_rule.product-totally-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(TotallySeparatedSpace (sp65)) :=
  have _h2623 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2624 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact715 («conditional_rule.product-totally-separated» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h2627 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2628 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact811 («conditional_rule.product-zero-dimensional» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  have _h2631 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2632 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact706 («conditional_rule.product-scattered» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(DiscreteTopology (sp65)) :=
  have _h2635 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared03.fact691 («conditional_rule.product-discrete-first-factor» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  have _h2638 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2639 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact694 («conditional_rule.product-metrizable» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  have _h2642 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2643 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact674 («conditional_rule.product-completely-metrizable» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic215 _ _ _ _ _ Shared03.fact690 Shared03.fact754
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(CompactSpace (sp65)) :=
  have _h2648 : Nonempty (ℕ × WithTopology Bool ⊤) := condition1178
  have _h2649 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared03.fact673 («conditional_rule.product-compact» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ParacompactSpace (sp65) :=
  propLogic126 _ _ _ Shared03.fact700 Shared03.fact754
    («conditional_rule.product-paracompact-compact» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : T0Space (sp64) :=
  propLogic5 _ _ _ Shared03.fact806 Shared03.fact38 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : T1Space (sp64) :=
  propLogic5 _ _ _ Shared03.fact767 Shared03.fact27 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

private theorem condition1211 : Nonempty TopologyByExample.Butterfly := by
  have h2659 : Nonempty TopologyByExample.Butterfly := inferInstance
  exact h2659

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(T2Space (sp64)) :=
  have _h2658 : Nonempty (OnePoint ℚ) := condition2
  have _h2660 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact807 («conditional_rule.product-t2» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(T25Space (sp64)) :=
  have _h2663 : Nonempty (OnePoint ℚ) := condition2
  have _h2664 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact772 («conditional_rule.product-urysohn» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  have _h2667 : Nonempty (OnePoint ℚ) := condition2
  have _h2668 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact773 («conditional_rule.product-functionally-hausdorff» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(RegularSpace (sp64)) :=
  have _h2671 : Nonempty (OnePoint ℚ) := condition2
  have _h2672 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(CompletelyRegularSpace (sp64)) :=
  have _h2675 : Nonempty (OnePoint ℚ) := condition2
  have _h2676 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(NormalSpace (sp64)) :=
  have _h2679 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-first-factor» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(CompletelyNormalSpace (sp64)) :=
  have _h2682 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(PerfectlyNormalSpace (sp64)) :=
  have _h2685 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : PreconnectedSpace (sp64) :=
  propLogic5 _ _ _ Shared03.fact766 Shared03.fact20 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h2690 : Nonempty (OnePoint ℚ) := condition2
  have _h2691 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1221 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(LocallyConnectedSpace (sp64)) :=
  have _h2696 : Nonempty (OnePoint ℚ) := condition2
  have _h2697 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(LocallyPathConnectedSpace (sp64)) :=
  have _h2700 : Nonempty (OnePoint ℚ) := condition2
  have _h2701 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic100 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1224 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp64)))

private theorem fact1226 : ¬(Subsingleton TopologyByExample.Butterfly) :=
  propLogic1 _ _ Shared03.fact5 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic167 _ _ _ Shared03.fact752 fact1226
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1227 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h2712 : Nonempty (OnePoint ℚ) := condition2
  have _h2713 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact37 («conditional_rule.product-strongly-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  have _h2716 : Nonempty (OnePoint ℚ) := condition2
  have _h2717 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact40 («conditional_rule.product-totally-path-disconnected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TotallyDisconnectedSpace (sp64)) :=
  have _h2720 : Nonempty (OnePoint ℚ) := condition2
  have _h2721 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact39 («conditional_rule.product-totally-disconnected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TotallySeparatedSpace (sp64)) :=
  have _h2724 : Nonempty (OnePoint ℚ) := condition2
  have _h2725 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact41 («conditional_rule.product-totally-separated» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h2728 : Nonempty (OnePoint ℚ) := condition2
  have _h2729 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact42 («conditional_rule.product-zero-dimensional» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h2732 : Nonempty (OnePoint ℚ) := condition2
  have _h2733 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact35 («conditional_rule.product-scattered» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(DiscreteTopology (sp64)) :=
  have _h2736 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic28 _ _ Shared03.fact771 («conditional_rule.product-discrete-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  have _h2739 : Nonempty (OnePoint ℚ) := condition2
  have _h2740 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact10 («conditional_rule.product-metrizable» (X := (OnePoint ℚ)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  have _h2743 : Nonempty (OnePoint ℚ) := condition2
  have _h2744 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact11 («conditional_rule.product-completely-metrizable» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic99 _ _ _ _ _ Shared03.fact754 Shared03.fact22
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(CompactSpace (sp64)) :=
  have _h2749 : Nonempty (OnePoint ℚ) := condition2
  have _h2750 : Nonempty TopologyByExample.Butterfly := condition1211
  propLogic97 _ _ _ Shared03.fact7 («conditional_rule.product-compact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ParacompactSpace (sp64) :=
  propLogic101 _ _ _ Shared03.fact754 Shared03.fact34
    («conditional_rule.product-compact-paracompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : T0Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact81 Shared02.fact787 («conditional_rule.sum-t0» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : T1Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact67 Shared02.fact788 («conditional_rule.sum-t1» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(T2Space (sp62)) :=
  propLogic93 _ _ _ Shared02.fact743 («conditional_rule.sum-t2» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(T25Space (sp62)) :=
  propLogic93 _ _ _ Shared02.fact766 («conditional_rule.sum-urysohn» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact767 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ)) (Y
    := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(RegularSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact781 («conditional_rule.sum-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact759 («conditional_rule.sum-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(NormalSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact772 («conditional_rule.sum-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact754 («conditional_rule.sum-completely-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact777 («conditional_rule.sum-perfectly-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

private theorem condition1251 : Nonempty ℝ := by
  have h2775 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h2775

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1252 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := by
  have h2777 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := inferInstance
  exact h2777

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(PreconnectedSpace (sp62)) :=
  have _h2776 : Nonempty ℝ := condition1251
  have _h2778 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h2781 : Nonempty ℝ := condition1251
  have _h2782 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact1254 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : LocallyConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact207 Shared02.fact771 («conditional_rule.sum-locally-connected» (X
    := (ℝ)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : LocallyPathConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact206 Shared02.fact770
    («conditional_rule.sum-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact769 («conditional_rule.sum-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact1253 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact792 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ))
    (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact1242 fact1260 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h2799 : Nonempty ℝ := condition1251
  have _h2800 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact789 («conditional_rule.sum-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact794 («conditional_rule.sum-totally-separated» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact796 («conditional_rule.sum-zero-dimensional» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact786 («conditional_rule.sum-scattered» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(DiscreteTopology (sp62)) :=
  propLogic93 _ _ _ Shared02.fact765 («conditional_rule.sum-discrete» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact744 («conditional_rule.sum-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic93 _ _ _ Shared02.fact745 («conditional_rule.sum-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact188 Shared02.fact764
    («conditional_rule.sum-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(CompactSpace (sp62)) :=
  propLogic68 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ParacompactSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact221 Shared02.fact773 («conditional_rule.sum-paracompact» (X :=
    (ℝ)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : T0Space (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact81 Shared02.fact787
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : T1Space (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact67 Shared02.fact788
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(T2Space (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact743
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(T25Space (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact766
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact767
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(RegularSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact781
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact759
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(NormalSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact772
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact754
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact777
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : PreconnectedSpace (sp39) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact182 Shared02.fact761
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : TopologyByExample.PathPreconnectedSpace (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact181 Shared02.fact774
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : TopologyByExample.ArcConnectedSpace (sp39) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact78 Shared02.fact740
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : LocallyConnectedSpace (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact207 Shared02.fact771
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : LocallyPathConnectedSpace (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact206 Shared02.fact770
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1289 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := by
  have h2855 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle :=
    TopologyByExample.OpcHewittStarDoubledCircle.nontrivial
  exact h2855

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  have _h2856 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := condition1289
  propLogic110 _ _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact182 Shared02.fact761
    Shared00.fact948 («conditional_rule.wedge-not-biconnected-left» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact1290 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact792
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact789
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact794
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact796
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact786
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(DiscreteTopology (sp39)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact765
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact744
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared02.fact745
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact188 Shared02.fact764
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(CompactSpace (sp39)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ParacompactSpace (sp39) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact768 Shared01.fact221 Shared02.fact773
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(T0Space (sp55)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(T1Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(T2Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(T25Space (sp55)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(RegularSpace (sp55)) :=
  propLogic93 _ _ _ Shared01.fact738 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic93 _ _ _ Shared01.fact745 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(NormalSpace (sp55)) :=
  propLogic93 _ _ _ Shared01.fact761 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic93 _ _ _ Shared01.fact744 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic93 _ _ _ Shared01.fact763 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

private theorem condition1314 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h2906 : Nonempty ℝ := condition1251
  let : Nonempty ℝ := h2906
  have h2907 : Nonempty (WithTopology Bool ⊤) := condition33
  let : Nonempty (WithTopology Bool ⊤) := h2907
  have h2905 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h2905

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(PreconnectedSpace (sp55)) :=
  have _h2908 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1314
  have _h2909 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h2912 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1314
  have _h2913 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1316 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : LocallyConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact209 Shared01.fact759 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : LocallyPathConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact210 Shared01.fact760
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : TopologyByExample.LocallyArcConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact205 Shared01.fact730
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1315 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

private theorem fact1322 : ¬(TopologyByExample.HasCountableDispersionSet (sp55)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1322 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h2930 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1314
  have _h2931 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(DiscreteTopology (sp55)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact190 Shared01.fact750
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(CompactSpace (sp55)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ParacompactSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact222 Shared01.fact762 («conditional_rule.sum-paracompact» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact1336 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

private theorem fact1337 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) :=
  propLogic13 _ _ fact132 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(T0Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1336 fact1337 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(T1Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact550 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(T2Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact529 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(T25Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(RegularSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact528 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1348 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact524 fact1348
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1350 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact546 fact1350
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1353 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) :=
  propLogic13 _ _ fact162 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(LocallyConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1336 fact1353
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1355 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) :=
  propLogic13 _ _ fact164 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1336 fact1355
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic196 _ _ _ fact1338 fact1346 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp14)) (h2 := h2))

private theorem fact1359 : ¬(TopologyByExample.UltraconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact527
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic141 _ _ _ _ fact1351 fact1356 fact1359 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp14)) (h3 := h3))

private theorem fact1361 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : TopologyByExample.StronglyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact526 fact1361
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1367 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) :=
  propLogic13 _ _ fact178 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1336 fact1367 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1372 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

private theorem fact1373 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic3 _ _ fact1372 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact537 fact1373
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

private theorem fact1376 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ParacompactSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1336 Shared03.fact523 fact1376
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : TopologyByExample.HasClosedPoint TopologyByExample.OpcHewittTelophase :=
  propLogic18 _ _ Shared01.fact294 («conditional_rule.one-point-compactification-has-closed-point»
    (X := (TopologyByExample.HewittTelophase)))

private theorem fact1379 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : T0Space TopologyByExample.OpcHewittTelophase :=
  propLogic14 _ _ Shared01.fact302 («conditional_rule.one-point-compactification-t0» (X :=
    (TopologyByExample.HewittTelophase)))

private theorem fact1381 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared03.fact738 Shared03.fact67 fact819 Shared03.fact79
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : T0Space (sp8) :=
  propLogic184 _ _ _ _ _ fact1378 fact1379 fact1380 fact1381 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : T1Space TopologyByExample.OpcHewittTelophase :=
  propLogic14 _ _ Shared01.fact292 («conditional_rule.one-point-compactification-t1» (X :=
    (TopologyByExample.HewittTelophase)))

private theorem fact1384 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared03.fact738 Shared03.fact67 fact821 Shared03.fact48
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : T1Space (sp8) :=
  propLogic184 _ _ _ _ _ fact1378 fact1379 fact1383 fact1384 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(T2Space TopologyByExample.OpcHewittTelophase) :=
  propLogic127 _ _ _ Shared01.fact303 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(T2Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1386 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(T25Space TopologyByExample.OpcHewittTelophase) :=
  propLogic127 _ _ _ Shared01.fact303 («conditional_rule.one-point-compactification-urysohn» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(T25Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic0 _ _ fact1388 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(RegularSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact299 («conditional_rule.one-point-compactification-regular» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(RegularSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1392 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(CompletelyRegularSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact287
    («conditional_rule.one-point-compactification-completely-regular» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1394 («conditional_rule.wedge-completely-regular» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(NormalSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic128 _ _ _ _ Shared01.fact292 Shared01.fact303
    («conditional_rule.one-point-compactification-normal» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(NormalSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1396 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(CompletelyNormalSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic28 _ _ Shared01.fact284
    («conditional_rule.one-point-compactification-not-completely-normal» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1398 («conditional_rule.wedge-completely-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(PerfectlyNormalSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact298 («conditional_rule.one-point-compactification-perfectly-normal»
    (X := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1400 («conditional_rule.wedge-perfectly-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpcHewittTelophase :=
    TopologyByExample.OpcHewittTelophase.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : PreconnectedSpace TopologyByExample.OpcHewittTelophase :=
  propLogic3 _ _ fact1402 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1404 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact730 Shared03.fact58
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : PreconnectedSpace (sp8) :=
  propLogic185 _ _ _ _ _ fact1378 fact1379 fact1403 fact1404 («conditional_rule.wedge-connected» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittTelophase :=
    TopologyByExample.OpcHewittTelophase.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : LocallyPathConnectedSpace TopologyByExample.OpcHewittTelophase :=
  propLogic4 _ _ fact1406 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpcHewittTelophase :=
  propLogic41 _ _ _ fact1403 fact1407 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1409 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact748 Shared03.fact68
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact1378 fact1379 fact1408 fact1409
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpcHewittTelophase) :=
    TopologyByExample.OpcHewittTelophase.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1411 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

private theorem fact1413 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact739
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1379 fact1413 («conditional_rule.wedge-locally-connected» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

private theorem fact1415 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact740
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1379 fact1415
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic0 _ _ Shared03.fact740 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

private theorem fact1418 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared03.fact738 Shared03.fact67 fact1417
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1379 fact1418 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic12 _ _ _ fact821 fact842 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

private theorem condition1421 : Nontrivial TopologyByExample.CofiniteRealChain := by
  have h3122 : Nontrivial TopologyByExample.CofiniteRealChain := inferInstance
  exact h3122

private theorem fact1422 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))) :=
  have _h3123 : Nontrivial TopologyByExample.CofiniteRealChain := condition1421
  propLogic110 _ _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact730 Shared03.fact58
    fact1420 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.CofiniteRealChain)))

private theorem fact1423 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic1 _ _ fact1422 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1424 : Nontrivial TopologyByExample.OpcHewittTelophase := by
  have h3126 : Nontrivial TopologyByExample.OpcHewittTelophase :=
    TopologyByExample.OpcHewittTelophase.nontrivial
  exact h3126

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h3127 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic110 _ _ _ _ _ _ fact1378 fact1379 fact1403 fact1404 fact1423
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact1425 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

private theorem fact1427 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact729 Shared03.fact46
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : TopologyByExample.StronglyConnectedSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact1378 fact1379 fact1402 fact1427
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact304
    («conditional_rule.one-point-compactification-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1429
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(TotallyDisconnectedSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact300
    («conditional_rule.one-point-compactification-totally-disconnected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1431 («conditional_rule.wedge-totally-disconnected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TotallySeparatedSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact305 («conditional_rule.one-point-compactification-totally-separated»
    (X := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1433 («conditional_rule.wedge-totally-separated» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(ZeroDimensionalSpace TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact307 («conditional_rule.one-point-compactification-zero-dimensional»
    (X := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1435 («conditional_rule.wedge-zero-dimensional» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic13 _ _ Shared01.fact301 («conditional_rule.one-point-compactification-scattered» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1437 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(DiscreteTopology TopologyByExample.OpcHewittTelophase) :=
  propLogic32 _ _ Shared01.fact278 («conditional_rule.one-point-compactification-not-discrete» (X
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(DiscreteTopology (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1439 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic0 _ _ fact1386 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1379 fact1441 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic0 _ _ fact1441 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1379 fact1443 («conditional_rule.wedge-completely-metrizable»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : CompactSpace TopologyByExample.OpcHewittTelophase :=
  propLogic25 _ («conditional_rule.one-point-compactification-compact» (X :=
    (TopologyByExample.HewittTelophase)))

private theorem fact1446 : CountablyCompactSpace TopologyByExample.OpcHewittTelophase :=
  propLogic4 _ _ fact1445 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1447 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.OpcHewittTelophase :=
  propLogic4 _ _ fact1446 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpcHewittTelophase :=
  propLogic3 _ _ fact1447 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1449 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact733 Shared03.fact59
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic185 _ _ _ _ _ fact1378 fact1379 fact1448 fact1449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1451 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))) :=
  propLogic173 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(CompactSpace (sp8)) :=
  propLogic192 _ _ _ _ _ fact1378 fact1379 fact1451 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ParacompactSpace TopologyByExample.OpcHewittTelophase :=
  propLogic4 _ _ fact1445 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1454 : ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared03.fact738 Shared03.fact67 Shared03.fact747 Shared03.fact45
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ParacompactSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact1378 fact1379 fact1453 fact1454 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))

private theorem fact1456 : TopologyByExample.HasClosedPoint (sp24) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(T0Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(T1Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(T2Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(T25Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(RegularSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(NormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact51
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(NormalSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact1456 Shared00.fact782 fact1464 («conditional_rule.wedge-normal» (X :=
    (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic114 _ _ _ _ _ fact1456 Shared00.fact782 fact1466
    («conditional_rule.wedge-completely-normal» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (sp24)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact58 Shared03.fact730
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : PreconnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ fact1456 Shared00.fact782 fact1469 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact68 Shared03.fact748
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact1456 Shared00.fact782 fact1471 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (sp24)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact43 Shared03.fact718
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ fact1456 Shared00.fact782 fact1473 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact739
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact1456 Shared00.fact782 fact1475
    («conditional_rule.wedge-locally-connected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact740
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact1456 Shared00.fact782 fact1477
    («conditional_rule.wedge-locally-path-connected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact738 fact1417
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact1456 Shared00.fact782 fact1479
    («conditional_rule.wedge-locally-arc-connected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic196 _ _ _ fact1457 fact1467 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp2)) (h2 := h2))

private theorem fact1482 : ¬(TopologyByExample.UltraconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact71
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

private theorem fact1483 : ¬(TopologyByExample.UltraconnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact1456 Shared00.fact782 fact1482 («conditional_rule.wedge-ultraconnected»
    (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic141 _ _ _ _ fact1472 fact1478 fact1483 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp2)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : TopologyByExample.StronglyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact46 Shared03.fact729
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (ℝ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : TopologyByExample.StronglyConnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact1456 Shared00.fact782 fact1485 fact1486
    («conditional_rule.wedge-strongly-connected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (sp24)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(DiscreteTopology (sp2)) :=
  propLogic71 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact1456 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact59 Shared03.fact733
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic70 _ _ _ _ _ fact1456 Shared00.fact782 fact1496 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (sp24)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(CompactSpace (sp2)) :=
  propLogic114 _ _ _ _ _ fact1456 Shared00.fact782 fact1498 («conditional_rule.wedge-compact» (X :=
    (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ParacompactSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact45 Shared03.fact747
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ParacompactSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact1456 Shared00.fact782 fact1500 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (sp24)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact79 fact819
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : T1Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact48 fact821
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(T2Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact52
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(T25Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact83
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(RegularSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact77
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h3298 : Nontrivial TopologyByExample.OpcHewittCondensedComb := condition838
  propLogic69 _ _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact58 Shared03.fact730
    Shared03.fact72 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1510 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact738 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

private theorem fact1520 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact1521 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic13 _ _ Shared01.fact622 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(T0Space (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1520 fact1521 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(T1Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact550 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(T2Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact529 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(T25Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(RegularSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact528 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1532 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact524 fact1532
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1534 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact546 fact1534
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1537 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic14 _ _ Shared01.fact617 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : LocallyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact545 fact1537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1539 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic13 _ _ Shared01.fact618 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1520 fact1539
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic196 _ _ _ fact1522 fact1530 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp13)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact1538 fact1540 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp13)))

private theorem fact1544 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact526 fact1544
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1550 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) :=
  propLogic13 _ _ Shared01.fact623 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1520 fact1550 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1555 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

private theorem fact1556 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic3 _ _ fact1555 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact537 fact1556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1559 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ParacompactSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1520 Shared03.fact523 fact1559
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))

private theorem fact1561 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : T0Space TopologyByExample.OpcHewittCondensedBernsteinCone :=
  propLogic14 _ _ Shared03.fact219 («conditional_rule.one-point-compactification-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

private theorem fact1563 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 fact1562 Shared03.fact79
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : T0Space (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1380 fact1563 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : T1Space TopologyByExample.OpcHewittCondensedBernsteinCone :=
  propLogic14 _ _ Shared03.fact209 («conditional_rule.one-point-compactification-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

private theorem fact1566 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 fact1565 Shared03.fact48
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : T1Space (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1383 fact1566 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(T2Space (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1386 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(T25Space (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(RegularSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1392 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1394 («conditional_rule.wedge-completely-regular» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(NormalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1396 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1398 («conditional_rule.wedge-completely-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1400 («conditional_rule.wedge-perfectly-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

private theorem fact1576 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact727 Shared03.fact58
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : PreconnectedSpace (sp5) :=
  propLogic185 _ _ _ _ _ fact1378 fact1561 fact1403 fact1576 («conditional_rule.wedge-connected» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

private theorem fact1578 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact742 Shared03.fact68
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1408 fact1578
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1411 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : LocallyConnectedSpace TopologyByExample.OpcHewittTelophase :=
  propLogic3 _ _ fact1407 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact1582 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact736 Shared03.fact75
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : LocallyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1581 fact1582
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1584 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact737
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1561 fact1584
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic0 _ _ Shared00.fact737 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

private theorem fact1587 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared00.fact735 Shared03.fact67 fact1586
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1561 fact1587 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact220
    («conditional_rule.one-point-compactification-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic12 _ _ _ fact1565 fact1589 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

private theorem fact1591 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))) :=
  have _h3463 : Nontrivial TopologyByExample.CofiniteRealChain := condition1421
  propLogic110 _ _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact727 Shared03.fact58
    fact1590 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

private theorem fact1592 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic1 _ _ fact1591 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h3466 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic110 _ _ _ _ _ _ fact1378 fact1561 fact1403 fact1576 fact1592
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact1593 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

private theorem fact1595 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact726 Shared03.fact46
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : TopologyByExample.StronglyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1402 fact1595
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1429
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1431 («conditional_rule.wedge-totally-disconnected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1433 («conditional_rule.wedge-totally-separated» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1435 («conditional_rule.wedge-zero-dimensional» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1437 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(DiscreteTopology (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1439 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1561 fact1441 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1561 fact1443 («conditional_rule.wedge-completely-metrizable»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

private theorem fact1605 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact730 Shared03.fact59
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic185 _ _ _ _ _ fact1378 fact1561 fact1448 fact1605
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1607 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))) :=
  propLogic173 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(CompactSpace (sp5)) :=
  propLogic192 _ _ _ _ _ fact1378 fact1561 fact1607 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

private theorem fact1609 : ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared00.fact735 Shared03.fact67 Shared00.fact741 Shared03.fact45
    («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ParacompactSpace (sp5) :=
  propLogic184 _ _ _ _ _ fact1378 fact1561 fact1453 fact1609 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))

private theorem fact1611 : TopologyByExample.HasClosedPoint (sp19) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(T0Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(T1Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(T2Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(T25Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(RegularSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(NormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact51
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(NormalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact1611 Shared00.fact782 fact1619 («conditional_rule.wedge-normal» (X :=
    (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact1611 Shared00.fact782 fact1621
    («conditional_rule.wedge-completely-normal» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : PreconnectedSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact58 Shared00.fact727
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : PreconnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact1611 Shared00.fact782 fact1624 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact68 Shared00.fact742
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact1611 Shared00.fact782 fact1626 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : TopologyByExample.ArcConnectedSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact43 Shared00.fact716
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact1611 Shared00.fact782 fact1628 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : LocallyConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact75 Shared00.fact736
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : LocallyConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact1611 Shared00.fact782 fact1630 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared00.fact737
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact1611 Shared00.fact782 fact1632
    («conditional_rule.wedge-locally-path-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared00.fact735 fact1586
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact1611 Shared00.fact782 fact1634
    («conditional_rule.wedge-locally-arc-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic196 _ _ _ fact1612 fact1622 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp0)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic8 _ _ _ fact1631 fact1633 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : TopologyByExample.StronglyConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact46 Shared00.fact726
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : TopologyByExample.StronglyConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact1611 Shared00.fact782 fact1638 fact1486
    («conditional_rule.wedge-strongly-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (sp19)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(DiscreteTopology (sp0)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact59 Shared00.fact730
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : TopologyByExample.CountablyMetacompactSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact1611 Shared00.fact782 fact1648 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (sp19)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(CompactSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(CompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact1611 Shared00.fact782 fact1650 («conditional_rule.wedge-compact» (X :=
    (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ParacompactSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact45 Shared00.fact741
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ParacompactSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact1611 Shared00.fact782 fact1652 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (sp19)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : T0Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact79 fact1562
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : T0Space (sp4) :=
  propLogic72 _ _ _ _ _ fact1611 Shared01.fact757 fact1654 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(T1Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(T2Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(T25Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(RegularSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(NormalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : PreconnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact1611 Shared01.fact757 fact1624 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact1611 Shared01.fact757 fact1626 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact1611 Shared01.fact757 fact1628 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : LocallyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact1611 Shared01.fact757 fact1630 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact1611 Shared01.fact757 fact1632
    («conditional_rule.wedge-locally-path-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact1611 Shared01.fact757 fact1634
    («conditional_rule.wedge-locally-arc-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic8 _ _ _ fact1668 fact1669 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic175 _ _ _ _ fact1656 fact1671 fact1663 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp4)) (h1
    := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : TopologyByExample.StronglyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact1611 Shared01.fact757 fact1638 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(DiscreteTopology (sp4)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact1611 Shared01.fact757 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact1611 Shared01.fact757 fact1648 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(CompactSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact1611 Shared01.fact757 fact1650 («conditional_rule.wedge-compact» (X :=
    (sp19)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ParacompactSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact1611 Shared01.fact757 fact1652 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (sp19)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : T1Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact48 fact1565
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(T2Space (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact52
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(T25Space (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact83
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(RegularSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact77
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

private theorem condition1692 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone := by
  have h3665 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone :=
    TopologyByExample.OpcHewittCondensedBernsteinCone.nontrivial
  exact h3665

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h3666 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone := condition1692
  propLogic69 _ _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact58 Shared00.fact727
    Shared03.fact72 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact1693 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(DiscreteTopology (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared00.fact735 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : T0Space (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact533 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(T1Space (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(T2Space (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(T25Space (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(RegularSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(NormalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : PreconnectedSpace (sp29) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact524 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact546 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : LocallyConnectedSpace (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact545 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : LocallyPathConnectedSpace (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact544 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ParacompactSpace (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact523 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact1720 : TopologyByExample.CountablyParacompactSpace (sp29) :=
  propLogic3 _ _ fact1719 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp29)))

private theorem fact1721 : ¬(CountablyCompactSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact521
    («conditional_rule.wedge-countably-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact1722 : ¬(PreirreducibleSpace (sp29)) :=
  propLogic27 _ _ _ fact1720 fact1721 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp29)))

private theorem fact1723 : ¬(TopologyByExample.UltraconnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact527
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic141 _ _ _ _ fact1714 fact1722 fact1723 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X := (sp29)) (h3
    := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic175 _ _ _ _ fact1704 fact1724 fact1711 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp29))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : TopologyByExample.StronglyConnectedSpace (sp29) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact526 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(DiscreteTopology (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact537 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(CompactSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared01.fact757 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact1737 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

private theorem fact1738 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact787 Shared03.fact79
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : T0Space (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1380 fact1738 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1740 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact788 Shared03.fact48
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : T1Space (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1383 fact1740 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(T2Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1386 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(T25Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(RegularSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1392 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1394 («conditional_rule.wedge-completely-regular» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(NormalSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1396 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1398 («conditional_rule.wedge-completely-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1400 («conditional_rule.wedge-perfectly-normal» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1750 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact761 Shared03.fact58
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : PreconnectedSpace (sp7) :=
  propLogic185 _ _ _ _ _ fact1378 fact1737 fact1403 fact1750 («conditional_rule.wedge-connected» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1752 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact774 Shared03.fact68
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle))
    (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1408 fact1752
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1411 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1755 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact771 Shared03.fact75
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : LocallyConnectedSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1581 fact1755
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1757 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact770 Shared03.fact74
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : LocallyPathConnectedSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1407 fact1757
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1759 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic149 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact1378 fact1737 fact1759 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittStarDoubledCircle) :=
  propLogic12 _ _ _ Shared02.fact788 Shared02.fact792 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

private theorem fact1762 : ¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))) :=
  have _h3807 : Nontrivial TopologyByExample.CofiniteRealChain := condition1421
  propLogic110 _ _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact761 Shared03.fact58
    fact1761 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

private theorem fact1763 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))) :=
  propLogic1 _ _ fact1762 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h3810 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic110 _ _ _ _ _ _ fact1378 fact1737 fact1403 fact1750 fact1763
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact1764 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

private theorem fact1766 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact760 Shared03.fact46
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : TopologyByExample.StronglyConnectedSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1402 fact1766
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1429
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1431 («conditional_rule.wedge-totally-disconnected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1433 («conditional_rule.wedge-totally-separated» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1435 («conditional_rule.wedge-zero-dimensional» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1437 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(DiscreteTopology (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1439 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact1378 fact1737 fact1441 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact1378 fact1737 fact1443 («conditional_rule.wedge-completely-metrizable»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1776 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)) :=
  propLogic109 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact764 Shared03.fact59
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic185 _ _ _ _ _ fact1378 fact1737 fact1448 fact1776
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))

private theorem fact1778 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(CompactSpace (sp7)) :=
  propLogic192 _ _ _ _ _ fact1378 fact1737 fact1778 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1780 : ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 Shared03.fact67 Shared02.fact773 Shared03.fact45
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ParacompactSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact1378 fact1737 fact1453 fact1780 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))

private theorem fact1782 : TopologyByExample.HasClosedPoint (sp22) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(T0Space (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(T1Space (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(T2Space (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(T25Space (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(RegularSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(NormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact51
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(NormalSpace (sp1)) :=
  propLogic73 _ _ _ _ _ fact1782 Shared00.fact782 fact1790 («conditional_rule.wedge-normal» (X :=
    (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic114 _ _ _ _ _ fact1782 Shared00.fact782 fact1792
    («conditional_rule.wedge-completely-normal» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (sp22)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : PreconnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact58 Shared02.fact761
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : PreconnectedSpace (sp1) :=
  propLogic70 _ _ _ _ _ fact1782 Shared00.fact782 fact1795 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact68 Shared02.fact774
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ fact1782 Shared00.fact782 fact1797 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (sp22)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact43 Shared02.fact740
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic70 _ _ _ _ _ fact1782 Shared00.fact782 fact1799 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : LocallyConnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact75 Shared02.fact771
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : LocallyConnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ fact1782 Shared00.fact782 fact1801 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : LocallyPathConnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact74 Shared02.fact770
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : LocallyPathConnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ fact1782 Shared00.fact782 fact1803 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic73 _ _ _ _ _ fact1782 Shared00.fact782 fact1805
    («conditional_rule.wedge-locally-arc-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic196 _ _ _ fact1783 fact1793 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp1)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact1807 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : TopologyByExample.StronglyConnectedSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact46 Shared02.fact760
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : TopologyByExample.StronglyConnectedSpace (sp1) :=
  propLogic72 _ _ _ _ _ fact1782 Shared00.fact782 fact1809 fact1486
    («conditional_rule.wedge-strongly-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (sp22)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(DiscreteTopology (sp1)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact59 Shared02.fact764
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic70 _ _ _ _ _ fact1782 Shared00.fact782 fact1819 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (sp22)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(CompactSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(CompactSpace (sp1)) :=
  propLogic114 _ _ _ _ _ fact1782 Shared00.fact782 fact1821 («conditional_rule.wedge-compact» (X :=
    (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ParacompactSpace (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact45 Shared02.fact773
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ParacompactSpace (sp1) :=
  propLogic72 _ _ _ _ _ fact1782 Shared00.fact782 fact1823 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (sp22)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : T0Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact79 Shared02.fact787
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : T0Space (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1825 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(T1Space (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(T2Space (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(T25Space (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(RegularSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(NormalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ fact1782 Shared01.fact757 fact1795 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1797 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : TopologyByExample.ArcConnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ fact1782 Shared01.fact757 fact1799 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : LocallyConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1801 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : LocallyPathConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1803 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ fact1782 Shared01.fact757 fact1805
    («conditional_rule.wedge-locally-arc-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(DiscreteTopology (sp6)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact1843 : ¬(Subsingleton (sp6)) :=
  propLogic1 _ _ fact1842 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic66 _ _ _ fact1838 fact1843 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact1844 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : TopologyByExample.StronglyConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1809 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic74 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic71 _ _ _ _ _ fact1782 Shared01.fact757 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ fact1782 Shared01.fact757 fact1819 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(CompactSpace (sp6)) :=
  propLogic114 _ _ _ _ _ fact1782 Shared01.fact757 fact1821 («conditional_rule.wedge-compact» (X :=
    (sp22)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ParacompactSpace (sp6) :=
  propLogic72 _ _ _ _ _ fact1782 Shared01.fact757 fact1823 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (sp22)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : T1Space (sp22) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact48 Shared02.fact788
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(T2Space (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact52
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(T25Space (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact83
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(RegularSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact77
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h4011 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := condition1289
  propLogic69 _ _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact58 Shared02.fact761
    Shared03.fact72 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact1864 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(DiscreteTopology (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared02.fact768 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittStarDoubledCircle)))

private theorem fact1874 : TopologyByExample.HasClosedPoint (sp27) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(T0Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(T1Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(T2Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(T25Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(RegularSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(NormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact51 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(NormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact1874 Shared00.fact782 fact1882 («conditional_rule.wedge-normal» (X :=
    (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic114 _ _ _ _ _ fact1874 Shared00.fact782 fact1884
    («conditional_rule.wedge-completely-normal» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (sp27)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : PreconnectedSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact58 fact1403
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ fact1874 Shared00.fact782 fact1887 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact68 fact1408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1889 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (sp27)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic71 _ _ _ _ _ Shared03.fact67 fact1378 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic114 _ _ _ _ _ fact1874 Shared00.fact782 fact1891 («conditional_rule.wedge-arc-connected»
    (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : LocallyConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact75 fact1581
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : LocallyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1893 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : LocallyPathConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact74 fact1407
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : LocallyPathConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1895 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : TopologyByExample.LocallyArcConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact73 fact1406
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : TopologyByExample.LocallyArcConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1897 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic196 _ _ _ fact1875 fact1885 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp3)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact1899 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : TopologyByExample.StronglyConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact46 fact1402
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : TopologyByExample.StronglyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1901 fact1486
    («conditional_rule.wedge-strongly-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (sp27)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(DiscreteTopology (sp3)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact59 fact1448
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic70 _ _ _ _ _ fact1874 Shared00.fact782 fact1911 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (sp27)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(CompactSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact44 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(CompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ fact1874 Shared00.fact782 fact1913 («conditional_rule.wedge-compact» (X :=
    (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ParacompactSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact45 fact1453
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ParacompactSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact1874 Shared00.fact782 fact1915 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (sp27)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : T0Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact79 fact1380
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : T0Space (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1917 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(T1Space (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(T2Space (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(T25Space (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(RegularSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(NormalSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : PreconnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1874 Shared01.fact757 fact1887 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1889 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic114 _ _ _ _ _ fact1874 Shared01.fact757 fact1891 («conditional_rule.wedge-arc-connected»
    (X := (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : LocallyConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1893 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : LocallyPathConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1895 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : TopologyByExample.LocallyArcConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1897 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(DiscreteTopology (sp9)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic38 _ _ _ fact1933 fact1934 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact1935 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : TopologyByExample.StronglyConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1901 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic74 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic71 _ _ _ _ _ fact1874 Shared01.fact757 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1874 Shared01.fact757 fact1911 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(CompactSpace (sp9)) :=
  propLogic114 _ _ _ _ _ fact1874 Shared01.fact757 fact1913 («conditional_rule.wedge-compact» (X :=
    (sp27)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ParacompactSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1874 Shared01.fact757 fact1915 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (sp27)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : T1Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact48 fact1383
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(T2Space (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact52 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(T25Space (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact83 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(RegularSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact77 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h4194 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact58 fact1403 Shared03.fact72
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact1955 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(DiscreteTopology (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 fact1378 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : T0Space (sp60) :=
  propLogic5 _ _ _ Shared03.fact806 Shared02.fact122 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : T1Space (sp60) :=
  propLogic5 _ _ _ Shared03.fact767 Shared02.fact110 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem condition1967 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h4220 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h4220

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(T2Space (sp60)) :=
  have _h4219 : Nonempty (OnePoint ℚ) := condition2
  have _h4221 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact807 («conditional_rule.product-t2» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(T25Space (sp60)) :=
  have _h4224 : Nonempty (OnePoint ℚ) := condition2
  have _h4225 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact772 («conditional_rule.product-urysohn» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h4228 : Nonempty (OnePoint ℚ) := condition2
  have _h4229 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact773 («conditional_rule.product-functionally-hausdorff» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(RegularSpace (sp60)) :=
  have _h4232 : Nonempty (OnePoint ℚ) := condition2
  have _h4233 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(CompletelyRegularSpace (sp60)) :=
  have _h4236 : Nonempty (OnePoint ℚ) := condition2
  have _h4237 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(NormalSpace (sp60)) :=
  have _h4240 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-first-factor» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(CompletelyNormalSpace (sp60)) :=
  have _h4243 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h4246 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : PreconnectedSpace (sp60) :=
  propLogic5 _ _ _ Shared03.fact766 Shared02.fact113 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h4251 : Nonempty (OnePoint ℚ) := condition2
  have _h4252 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact98 («conditional_rule.product-path-connected» (X := (OnePoint ℚ))
    (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact1977 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(LocallyConnectedSpace (sp60)) :=
  have _h4257 : Nonempty (OnePoint ℚ) := condition2
  have _h4258 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(LocallyPathConnectedSpace (sp60)) :=
  have _h4261 : Nonempty (OnePoint ℚ) := condition2
  have _h4262 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact127 («conditional_rule.product-locally-path-connected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact1980 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic167 _ _ _ Shared03.fact752 Shared02.fact97
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact1982 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h4271 : Nonempty (OnePoint ℚ) := condition2
  have _h4272 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact130 («conditional_rule.product-strongly-connected» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : TopologyByExample.TotallyPathDisconnectedSpace (sp60) :=
  propLogic5 _ _ _ Shared03.fact809 Shared02.fact93 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h4277 : Nonempty (OnePoint ℚ) := condition2
  have _h4278 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact131 («conditional_rule.product-totally-disconnected» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h4281 : Nonempty (OnePoint ℚ) := condition2
  have _h4282 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact132 («conditional_rule.product-totally-separated» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h4285 : Nonempty (OnePoint ℚ) := condition2
  have _h4286 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact135 («conditional_rule.product-zero-dimensional» (X := (OnePoint
    ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  have _h4289 : Nonempty (OnePoint ℚ) := condition2
  have _h4290 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact117 («conditional_rule.product-scattered» (X := (OnePoint ℚ)) (Y
    := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(DiscreteTopology (sp60)) :=
  have _h4293 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic28 _ _ Shared03.fact771 («conditional_rule.product-discrete-first-factor» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h4296 : Nonempty (OnePoint ℚ) := condition2
  have _h4297 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic100 _ _ _ Shared03.fact756 («conditional_rule.product-metrizable» (X := (OnePoint ℚ)) (Y
    := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h4300 : Nonempty (OnePoint ℚ) := condition2
  have _h4301 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact103 («conditional_rule.product-completely-metrizable» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic99 _ _ _ _ _ Shared03.fact754 Shared02.fact115
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(CompactSpace (sp60)) :=
  have _h4306 : Nonempty (OnePoint ℚ) := condition2
  have _h4307 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1967
  propLogic97 _ _ _ Shared02.fact102 («conditional_rule.product-compact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ParacompactSpace (sp60) :=
  propLogic101 _ _ _ Shared03.fact754 Shared02.fact107
    («conditional_rule.product-compact-paracompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact1996 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

private theorem fact1997 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  propLogic13 _ _ fact509 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(T0Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact1997 («conditional_rule.wedge-t0» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact1999 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4319 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(T1Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact1999 («conditional_rule.wedge-t1» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2001 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4324 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(T2Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact2001 («conditional_rule.wedge-t2» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2003 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4329 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(T25Space (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact2003 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2005 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4334 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact1996 fact2005
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2007 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4339 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(RegularSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact2007 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2009 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  have _h4344 : Nonempty TopologyByExample.OmegaOneTailRationalsIndiscrete := condition534
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact1996 fact2009
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2011 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : NormalSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact363 fact2011
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2013 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic14 _ _ fact527 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : CompletelyNormalSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact344 fact2013
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2016 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : PreconnectedSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact351 fact2016
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2020 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  propLogic13 _ _ fact538 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1996 fact2020
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2024 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) :=
  propLogic62 _ _ fact550 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h4376 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition698
  propLogic69 _ _ _ _ _ _ Shared03.fact337 fact1996 Shared03.fact351 fact2016 fact2024
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact2025 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(DiscreteTopology (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2036 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

private theorem fact2037 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic3 _ _ fact2036 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact158 fact2037
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2039 : CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : CompactSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact141 fact2039
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

private theorem fact2041 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ParacompactSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact1996 Shared00.fact181 fact2041
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(T0Space (sp42)) :=
  propLogic47 _ _ Shared03.fact738 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(T1Space (sp42)) :=
  propLogic1 _ _ fact2043 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp42)))

private theorem fact2045 : WeaklyLocallyCompactSpace TopologyByExample.OpcHewittCondensedComb :=
  propLogic4 _ _ Shared03.fact719 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

private theorem fact2046 : WeaklyLocallyCompactSpace (sp42) :=
  propLogic45 _ _ _ Shared03.fact738 fact2045
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(RegularSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic55 _ _ _ _ Shared03.fact735 Shared03.fact745
    («conditional_rule.one-point-compactification-regular-iff» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(RegularSpace (sp42)) :=
  propLogic46 _ _ _ Shared03.fact738 fact2047 («conditional_rule.indiscrete-tail-blowup-regular» (X
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(T2Space (sp42)) :=
  propLogic39 _ _ _ fact2046 fact2048 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact2049 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic0 _ _ fact2050 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(CompletelyRegularSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared03.fact744
    («conditional_rule.one-point-compactification-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic44 _ _ _ Shared03.fact738 fact2052
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(NormalSpace (sp42)) :=
  propLogic46 _ _ _ Shared03.fact738 Shared03.fact746
    («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic44 _ _ _ Shared03.fact738 Shared03.fact728
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(PerfectlyNormalSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact270 («conditional_rule.one-point-compactification-perfectly-normal»
    (X := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic46 _ _ _ Shared03.fact738 fact2056
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : PreconnectedSpace (sp42) :=
  propLogic43 _ _ _ Shared03.fact738 Shared03.fact730
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic45 _ _ _ Shared03.fact738 Shared03.fact748
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic24 _ _ Shared03.fact738 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic46 _ _ _ Shared03.fact738 Shared03.fact739
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic46 _ _ _ Shared03.fact738 Shared03.fact740
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic47 _ _ Shared03.fact738
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic24 _ _ Shared03.fact738 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact2064 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic47 _ _ Shared03.fact738
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic47 _ _ Shared03.fact738
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic0 _ _ fact2067 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact2049 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic47 _ _ Shared03.fact738 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic0 _ _ fact2043 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact2061 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2048 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2073 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic43 _ _ _ Shared03.fact738 Shared03.fact733
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : CompactSpace (sp42) :=
  propLogic43 _ _ _ Shared03.fact738 Shared03.fact719
    («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ParacompactSpace (sp42) :=
  propLogic45 _ _ _ Shared03.fact738 Shared03.fact747
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : T0Space (sp41) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact755 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(T1Space (sp41)) :=
  propLogic97 _ _ _ Shared01.fact764 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(T2Space (sp41)) :=
  propLogic97 _ _ _ Shared01.fact765 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(T25Space (sp41)) :=
  propLogic97 _ _ _ Shared01.fact769 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic97 _ _ _ Shared01.fact754 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(RegularSpace (sp41)) :=
  propLogic97 _ _ _ Shared01.fact738 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic97 _ _ _ Shared01.fact745 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(NormalSpace (sp41)) :=
  propLogic97 _ _ _ Shared01.fact761 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic97 _ _ _ Shared01.fact744 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

private theorem condition2088 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h4503 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h4503

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(PreconnectedSpace (sp41)) :=
  have _h4504 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2088
  have _h4505 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h4508 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2088
  have _h4509 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact2090 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : LocallyConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact759 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact2089 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic8 _ _ _ fact2092 fact2090 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h4524 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2088
  have _h4525 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(DiscreteTopology (sp41)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic138 _ _ _ Shared03.fact445 Shared01.fact750
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : CompactSpace (sp41) :=
  propLogic138 _ _ _ Shared03.fact442 Shared01.fact736 («conditional_rule.sum-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ParacompactSpace (sp41) :=
  propLogic138 _ _ _ Shared02.fact504 Shared01.fact762 («conditional_rule.sum-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : T0Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact941 fact1380
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : T1Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact657 fact1383
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(T2Space (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1378 fact1386 («conditional_rule.wedge-t2» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(T25Space (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1378 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1378 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(RegularSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1378 fact1392 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1378 fact1394
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(NormalSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1378 fact1396 («conditional_rule.wedge-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1378 fact1398
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : PreconnectedSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact437 fact1403
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : TopologyByExample.PathPreconnectedSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact455 fact1408
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1378 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : LocallyConnectedSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact417 fact1581
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h4582 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact437 fact1403 Shared00.fact640
    («conditional_rule.wedge-not-biconnected-left» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact2125 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(DiscreteTopology (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 fact1378 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact445 fact1448
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : CompactSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1378 Shared03.fact442 fact1445
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ParacompactSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1378 Shared02.fact504 fact1453
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic47 _ _ Shared01.fact757 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(T0Space (sp20)) :=
  propLogic93 _ _ _ fact2139 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2141 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic1 _ _ fact2139 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(T1Space (sp20)) :=
  propLogic93 _ _ _ fact2141 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2143 : WeaklyLocallyCompactSpace TopologyByExample.OverlappingInterval :=
  propLogic4 _ _ Shared01.fact736 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2144 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) :=
  propLogic45 _ _ _ Shared01.fact757 fact2143
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic46 _ _ _ Shared01.fact757 Shared01.fact738
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic39 _ _ _ fact2144 fact2145 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(T2Space (sp20)) :=
  propLogic93 _ _ _ fact2146 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2148 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic1 _ _ fact2146 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(T25Space (sp20)) :=
  propLogic93 _ _ _ fact2148 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2150 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2148 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic93 _ _ _ fact2150 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(RegularSpace (sp20)) :=
  propLogic93 _ _ _ fact2145 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2153 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic44 _ _ _ Shared01.fact757 Shared01.fact745
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic93 _ _ _ fact2153 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2155 : ¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic46 _ _ _ Shared01.fact757 Shared01.fact761
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(NormalSpace (sp20)) :=
  propLogic93 _ _ _ fact2155 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2157 : ¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic44 _ _ _ Shared01.fact757 Shared01.fact744
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic93 _ _ _ fact2157 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2159 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic46 _ _ _ Shared01.fact757 Shared01.fact763
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic93 _ _ _ fact2159 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2161 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) := by
  have h4656 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) := inferInstance
  exact h4656

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(PreconnectedSpace (sp20)) :=
  have _h4655 : Nonempty TopologyByExample.OverlappingInterval := condition931
  have _h4657 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) := condition2161
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  have _h4660 : Nonempty TopologyByExample.OverlappingInterval := condition931
  have _h4661 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) := condition2161
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic0 _ _ fact2163 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp20)))

private theorem fact2165 : LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) :=
  propLogic45 _ _ _ Shared01.fact757 Shared01.fact759
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : LocallyConnectedSpace (sp20) :=
  propLogic137 _ _ _ Shared01.fact759 fact2165 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2167 : LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) :=
  propLogic45 _ _ _ Shared01.fact757 Shared01.fact760
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : LocallyPathConnectedSpace (sp20) :=
  propLogic137 _ _ _ Shared01.fact760 fact2167 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11
