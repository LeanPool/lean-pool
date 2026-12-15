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
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteLoop
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteTail
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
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
import LeanPool.TopologyByExample.Theorems.DispersionExamples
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(CompletelyNormalSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1064 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic179 _ _ fact1066 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(PerfectlyNormalSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1066 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic179 _ _ fact1068 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1070 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := by
  have h2307 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := inferInstance
  exact h2307

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(PreconnectedSpace (sp46)) :=
  have _h2308 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  have _h2309 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h2312 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  have _h2313 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1072 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : LocallyConnectedSpace (sp46) :=
  propLogic178 _ _ fact631 fact631 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : LocallyPathConnectedSpace (sp46) :=
  propLogic178 _ _ fact608 fact608 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic179 _ _ fact609 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1071 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic8 _ _ _ fact1074 fact1072 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h2328 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  have _h2329 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(DiscreteTopology TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact609 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic10 _ _ _ fact608 fact1080 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact1081 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TotallyDisconnectedSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic9 _ _ _ fact625 fact1080 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact1083 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TotallySeparatedSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact610 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic179 _ _ fact1085 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(ZeroDimensionalSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic9 _ _ _ fact625 fact1059 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic179 _ _ fact1087 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

private theorem fact1089 : ¬(Subsingleton TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact1080 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic11 _ _ _ fact627 fact1089 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic179 _ _ fact1090 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(DiscreteTopology (sp46)) :=
  propLogic179 _ _ fact1080 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact610 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic179 _ _ fact1093 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1093 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic179 _ _ fact1095 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic178 _ _ fact1097 fact1097 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

private theorem fact1099 : ¬(WeaklyLocallyCompactSpace TopologyByExample.HewittStarIndiscreteLoop)
    :=
  propLogic27 _ _ _ fact607 fact1060 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(CompactSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact1099 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(CompactSpace (sp46)) :=
  propLogic179 _ _ fact1100 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(ParacompactSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic39 _ _ _ fact607 fact1064 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(ParacompactSpace (sp46)) :=
  propLogic179 _ _ fact1102 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(T0Space (sp51)) :=
  propLogic47 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(T1Space (sp51)) :=
  propLogic1 _ _ fact1104 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic81 _ _ _ fact453 fact458 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic120 _ _ _ fact453 fact459 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(T2Space (sp51)) :=
  propLogic10 _ _ _ fact1106 fact1107 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(T25Space (sp51)) :=
  propLogic1 _ _ fact1108 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic0 _ _ fact1109 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : RegularSpace (sp51) :=
  propLogic81 _ _ _ fact453 fact454 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(CompletelyRegularSpace (sp51)) :=
  propLogic120 _ _ _ fact453 fact472 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(NormalSpace (sp51)) :=
  propLogic84 _ _ _ fact453 fact475 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic120 _ _ _ fact453 fact477 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic84 _ _ _ fact453 fact479 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : PreconnectedSpace (sp51) :=
  propLogic61 _ _ _ fact453 fact456 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : LocallyConnectedSpace (sp51) :=
  propLogic81 _ _ _ fact453 fact558 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : LocallyPathConnectedSpace (sp51) :=
  propLogic81 _ _ _ fact453 fact457
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic47 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic24 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic47 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic47 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic0 _ _ fact1123 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic1 _ _ fact1108 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic47 _ _ fact453 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic0 _ _ fact1104 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp51)))

private theorem fact1128 : ¬(WeaklyLocallyCompactSpace (sp51)) :=
  propLogic84 _ _ _ fact453 fact492
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(DiscreteTopology (sp51)) :=
  propLogic0 _ _ fact1128 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic0 _ _ fact1115 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic0 _ _ fact1130 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittStarIndiscreteTail :=
    TopologyByExample.HewittStarIndiscreteTail.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic61 _ _ _ fact453 fact1132
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(CompactSpace (sp51)) :=
  propLogic120 _ _ _ fact453 fact510 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(ParacompactSpace (sp51)) :=
  propLogic84 _ _ _ fact453 fact512 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : T0Space (sp44) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1119 Shared03.fact291
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : T1Space (sp44) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1105 Shared03.fact271
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(T2Space (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact267
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(T25Space (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact284
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(RegularSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact279
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(NormalSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact275
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact276
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact290
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : PreconnectedSpace (sp44) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1094 Shared03.fact280
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1113 Shared03.fact289
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1080 Shared03.fact264
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : LocallyConnectedSpace (sp44) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1109 Shared03.fact288
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : LocallyPathConnectedSpace (sp44) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1110 Shared03.fact285
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  have _h2472 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition345
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1094 Shared03.fact280
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1152 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact286
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact293
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact295
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact296
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact294
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(DiscreteTopology (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact282
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact268
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact269
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared01.fact1098 Shared03.fact281
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(CompactSpace (sp44)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact266
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(ParacompactSpace (sp44)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact273 Shared03.fact265
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(T0Space (sp50)) :=
  propLogic47 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(T1Space (sp50)) :=
  propLogic1 _ _ fact1166 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : LocallyPathConnectedSpace (sp50) :=
  propLogic81 _ _ _ fact606 fact608
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic47 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(T2Space (sp50)) :=
  propLogic10 _ _ _ fact1168 fact1169 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(T25Space (sp50)) :=
  propLogic1 _ _ fact1170 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic0 _ _ fact1171 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : RegularSpace (sp50) :=
  propLogic81 _ _ _ fact606 fact607 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(CompletelyRegularSpace (sp50)) :=
  propLogic120 _ _ _ fact606 fact1060 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(NormalSpace (sp50)) :=
  propLogic84 _ _ _ fact606 fact1064 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic120 _ _ _ fact606 fact1066 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic84 _ _ _ fact606 fact1068 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : PreconnectedSpace (sp50) :=
  propLogic61 _ _ _ fact606 fact625 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic81 _ _ _ fact606 fact628 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : TopologyByExample.ArcConnectedSpace (sp50) :=
  propLogic61 _ _ _ fact606 fact627 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : LocallyConnectedSpace (sp50) :=
  propLogic81 _ _ _ fact606 fact631 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic24 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact1182 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  propLogic47 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic47 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic0 _ _ fact1185 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic1 _ _ fact1170 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic47 _ _ fact606 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic0 _ _ fact1166 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp50)))

private theorem fact1190 : ¬(WeaklyLocallyCompactSpace (sp50)) :=
  propLogic84 _ _ _ fact606 fact1099
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(DiscreteTopology (sp50)) :=
  propLogic0 _ _ fact1190 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic0 _ _ fact1177 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic0 _ _ fact1192 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic61 _ _ _ fact606 fact1097
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(CompactSpace (sp50)) :=
  propLogic120 _ _ _ fact606 fact1100 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(ParacompactSpace (sp50)) :=
  propLogic84 _ _ _ fact606 fact1102 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : T0Space (sp58) :=
  propLogic178 _ _ Shared01.fact302 Shared01.fact302 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : T1Space (sp58) :=
  propLogic178 _ _ Shared01.fact292 Shared01.fact292 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(T2Space (sp58)) :=
  propLogic179 _ _ Shared01.fact303 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(T25Space (sp58)) :=
  propLogic179 _ _ Shared01.fact306 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact291 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(RegularSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact299 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact287 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(NormalSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact284 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact285 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact298 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

private theorem condition1207 : Nonempty TopologyByExample.HewittTelophase := by
  have h2583 : Nonempty TopologyByExample.HewittTelophase := inferInstance
  exact h2583

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(PreconnectedSpace (sp58)) :=
  have _h2584 : Nonempty TopologyByExample.HewittTelophase := condition1207
  have _h2585 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h2588 : Nonempty TopologyByExample.HewittTelophase := condition1207
  have _h2589 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact1209 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : LocallyConnectedSpace (sp58) :=
  propLogic178 _ _ Shared01.fact296 Shared01.fact296 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : LocallyPathConnectedSpace (sp58) :=
  propLogic178 _ _ Shared01.fact295 Shared01.fact295 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : TopologyByExample.LocallyArcConnectedSpace (sp58) :=
  propLogic178 _ _ Shared01.fact282 Shared01.fact282 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic0 _ _ fact1208 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact304 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic12 _ _ _ fact1198 fact1215 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h2606 : Nonempty TopologyByExample.HewittTelophase := condition1207
  have _h2607 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact300 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact305 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact307 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact301 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(DiscreteTopology (sp58)) :=
  propLogic179 _ _ Shared01.fact289 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact279 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact280 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic178 _ _ fact987 fact987 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(CompactSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact278 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(ParacompactSpace (sp58)) :=
  propLogic179 _ _ Shared01.fact277 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic93 _ _ _ Shared02.fact905 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

private theorem condition1229 : Nonempty TopologyByExample.LongLine := by
  have h2633 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h2633

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(PreconnectedSpace (sp77)) :=
  have _h2632 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  have _h2634 : Nonempty TopologyByExample.LongLine := condition1229
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h2637 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  have _h2638 : Nonempty TopologyByExample.LongLine := condition1229
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact1231 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact1230 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic8 _ _ _ Shared02.fact1144 fact1231 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h2647 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  have _h2648 : Nonempty TopologyByExample.LongLine := condition1229
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared02.fact878 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared00.fact458 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic68 _ _ _ Shared00.fact460 («conditional_rule.sum-totally-separated» (X := (WithTopology
    (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic93 _ _ _ Shared02.fact968 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  propLogic68 _ _ _ Shared00.fact455 («conditional_rule.sum-scattered» (X := (WithTopology (ℝ) ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(DiscreteTopology (sp77)) :=
  propLogic68 _ _ _ Shared02.fact877 («conditional_rule.sum-discrete» (X := (WithTopology (ℝ) ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic68 _ _ _ Shared00.fact433 («conditional_rule.sum-metrizable» (X := (WithTopology (ℝ) ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic68 _ _ _ Shared00.fact434 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic137 _ _ _ Shared00.fact442 Shared03.fact449
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(CompactSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X := (WithTopology (ℝ) ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(ParacompactSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X := (WithTopology (ℝ)
    ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(T0Space (sp64)) :=
  propLogic107 _ _ Shared01.fact167 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(T1Space (sp64)) :=
  propLogic107 _ _ Shared01.fact169 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(T2Space TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ Shared01.fact169 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(T2Space (sp64)) :=
  propLogic32 _ _ fact1249 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(T25Space TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact1249 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(T25Space (sp64)) :=
  propLogic107 _ _ fact1251 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.InterlockingInterval) :=
  propLogic12 _ _ _ Shared00.fact470 Shared00.fact485 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic107 _ _ fact1253 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem fact1255 : SecondCountableTopology TopologyByExample.InterlockingInterval :=
    TopologyByExample.InterlockingInterval.instSecondCountableTopology

private theorem fact1256 : TopologyByExample.SigmaLocallyFiniteBase
    TopologyByExample.InterlockingInterval :=
  propLogic4 _ _ fact1255 (fun _ ↦
    «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(RegularSpace TopologyByExample.InterlockingInterval) :=
  propLogic39 _ _ _ fact1256 Shared00.fact477 (fun _ _ ↦
    «conditional_rule.regular-sigma-locally-finite-base-implies-countably-paracompact» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(RegularSpace (sp64)) :=
  propLogic32 _ _ fact1257 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(CompletelyRegularSpace (sp64)) :=
  propLogic107 _ _ Shared00.fact472 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(NormalSpace (sp64)) :=
  propLogic32 _ _ Shared00.fact481 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic32 _ _ Shared01.fact671 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(PerfectlyNormalSpace TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ Shared00.fact477 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic13 _ _ fact1262 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : TopologyByExample.PathPreconnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : PreconnectedSpace (sp64) :=
  propLogic3 _ _ fact1264 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : TopologyByExample.ArcConnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : LocallyConnectedSpace (sp64) :=
  propLogic4 _ _ Shared01.fact161 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : LocallyPathConnectedSpace (sp64) :=
  propLogic18 _ _ Shared01.fact165 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : TopologyByExample.LocallyArcConnectedSpace (sp64) :=
  propLogic18 _ _ Shared01.fact158 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

private theorem condition1270 : Nonempty TopologyByExample.InterlockingInterval := by
  have h2717 : Nonempty TopologyByExample.InterlockingInterval := inferInstance
  exact h2717

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  have _h2718 : Nonempty TopologyByExample.InterlockingInterval := condition1270
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1271 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h2723 : Nonempty TopologyByExample.InterlockingInterval := condition1270
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic1 _ _ fact1248 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic1 _ _ fact1248 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic1 _ _ fact1250 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h2732 : Nonempty TopologyByExample.InterlockingInterval := condition1270
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h2735 : Nonempty TopologyByExample.InterlockingInterval := condition1270
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.InterlockingInterval) :=
  propLogic0 _ _ fact1249 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic32 _ _ fact1279 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(DiscreteTopology (sp64)) :=
  propLogic0 _ _ fact1280 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp64)))

private theorem fact1282 : ¬(¬ IsMeagre (Set.univ : Set TopologyByExample.InterlockingInterval))
    := TopologyByExample.InterlockingInterval.not_not_isMeagre_univ

private theorem fact1283 : ¬(BaireSpace TopologyByExample.InterlockingInterval) :=
  have _h2746 : Nonempty TopologyByExample.InterlockingInterval := condition1270
  propLogic0 _ _ fact1282 (fun _ ↦ «conditional_rule.baire-nonempty-implies-second-category» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact1283 (fun _ ↦ «conditional_rule.completely-metrizable-implies-baire» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic32 _ _ fact1284 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic105 _ _ Shared00.fact476 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(CompactSpace (sp64)) :=
  propLogic32 _ _ Shared00.fact465 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(ParacompactSpace (sp64)) :=
  propLogic13 _ _ Shared00.fact482 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : T0Space (sp69) :=
  propLogic105 _ _ Shared01.fact302 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : T1Space (sp69) :=
  propLogic105 _ _ Shared01.fact292 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(T2Space (sp69)) :=
  propLogic32 _ _ Shared01.fact303 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(T25Space (sp69)) :=
  propLogic107 _ _ Shared01.fact306 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic107 _ _ Shared01.fact291 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(RegularSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact299 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic107 _ _ Shared01.fact287 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(NormalSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact284 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact285 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic13 _ _ Shared01.fact298 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : PreconnectedSpace (sp69) :=
  propLogic3 _ _ fact1299 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : TopologyByExample.ArcConnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : LocallyConnectedSpace (sp69) :=
  propLogic4 _ _ Shared01.fact296 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : LocallyPathConnectedSpace (sp69) :=
  propLogic18 _ _ Shared01.fact295 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : TopologyByExample.LocallyArcConnectedSpace (sp69) :=
  propLogic18 _ _ Shared01.fact282 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  have _h2789 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact1305 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h2794 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact279 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact1308 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic10 _ _ _ fact1303 fact1309 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic9 _ _ _ fact1300 fact1309 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact1291 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(ZeroDimensionalSpace (sp69)) :=
  have _h2807 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  have _h2810 : Nonempty TopologyByExample.HewittTelophase := condition1207
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact280
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic105 _ _ fact987 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(CompactSpace (sp69)) :=
  propLogic32 _ _ Shared01.fact278 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(ParacompactSpace (sp69)) :=
  propLogic13 _ _ Shared01.fact277 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : T0Space (sp68) :=
  propLogic5 _ _ _ Shared02.fact538 Shared02.fact839 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1320 : Nonempty TopologyByExample.IntegerBroom := by
  have h2823 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h2823

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(T1Space (sp68)) :=
  have _h2824 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2825 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(T2Space (sp68)) :=
  have _h2828 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2829 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(T25Space (sp68)) :=
  have _h2832 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2833 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  have _h2836 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2837 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(RegularSpace (sp68)) :=
  have _h2840 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2841 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(CompletelyRegularSpace (sp68)) :=
  have _h2844 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2845 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(NormalSpace (sp68)) :=
  have _h2848 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic28 _ _ Shared02.fact809 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(CompletelyNormalSpace (sp68)) :=
  have _h2851 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(PerfectlyNormalSpace (sp68)) :=
  have _h2854 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : PreconnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact530 Shared02.fact820 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h2859 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2860 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic97 _ _ _ Shared01.fact491 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact1331 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(LocallyConnectedSpace (sp68)) :=
  have _h2865 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2866 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(LocallyPathConnectedSpace (sp68)) :=
  have _h2869 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2870 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact1334 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic167 _ _ _ Shared02.fact517 Shared02.fact822
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1336 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : TopologyByExample.StronglyConnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact536 Shared01.fact494 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  have _h2881 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2882 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TotallyDisconnectedSpace (sp68)) :=
  have _h2885 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2886 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TotallySeparatedSpace (sp68)) :=
  have _h2889 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2890 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h2893 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2894 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  have _h2897 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2898 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(DiscreteTopology (sp68)) :=
  have _h2901 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  have _h2904 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2905 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  have _h2908 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2909 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic100 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic99 _ _ _ _ _ Shared02.fact522 Shared01.fact481
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(CompactSpace (sp68)) :=
  have _h2914 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h2915 : Nonempty TopologyByExample.KirchSpace := condition814
  propLogic97 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(ParacompactSpace (sp68)) :=
  have _h2918 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(T0Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact612 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(T1Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact614 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(T2Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact610 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(T25Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact611 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1056
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(RegularSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1060
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(NormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1064 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1066
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1068
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : PreconnectedSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact530 fact625
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact529 fact628
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic111 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact609
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h2953 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := condition635
  propLogic110 _ _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact530 fact625 Shared02.fact540
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact1366 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : TopologyByExample.StronglyConnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact536 fact624
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1081
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1083
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1085
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1087
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1090 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(DiscreteTopology (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1080 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1093 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1095
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact606 Shared02.fact533 fact1097
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(CompactSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact606 fact1100 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(ParacompactSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact606 fact1102 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : T0Space (sp8) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact538 Shared00.fact134
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(T1Space (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact135
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(T2Space (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact98
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(T25Space (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact118
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact119
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(RegularSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact107
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact108
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(NormalSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact105
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact106
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact125
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : PreconnectedSpace (sp8) :=
  propLogic185 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact530 Shared00.fact110
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact529 Shared00.fact109
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact95
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact123
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

private theorem fact1396 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))) :=
  propLogic23 _ _ Shared00.fact681 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.LongLine)))

private theorem fact1397 : ¬(TopologyByExample.UltraconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 fact1396
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic141 _ _ _ _ fact1391 fact1394 fact1397 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp8)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic175 _ _ _ _ fact1381 fact1398 fact1388 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp8)) (h1
    := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : TopologyByExample.StronglyConnectedSpace (sp8) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact536 Shared00.fact132
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact137
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact136
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact138
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact116
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact131
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(DiscreteTopology (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact117
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact99
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact100
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic185 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared02.fact533 Shared00.fact115
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(CompactSpace (sp8)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact97
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(ParacompactSpace (sp8)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared00.fact121 Shared00.fact124
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : T0Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact741 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : T1Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact735 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(T2Space (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(T25Space (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(RegularSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(NormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : PreconnectedSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact261 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact240 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h3078 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact261 Shared01.fact288
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact1428 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : TopologyByExample.StronglyConnectedSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared03.fact720 Shared01.fact281
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(DiscreteTopology (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact262 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(CompactSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(ParacompactSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared01.fact294 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(T0Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact453 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(T1Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact453 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(T2Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact453 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(T25Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact453 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : RegularSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact721 fact454
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(NormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact727 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : PreconnectedSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact261 fact456
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact240 fact458
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 fact453 fact459 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h3139 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := condition488
  propLogic69 _ _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact261 fact456 Shared01.fact267
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1458 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : TopologyByExample.StronglyConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact453 Shared03.fact720 fact455
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(DiscreteTopology (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact262 fact1132
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(CompactSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(ParacompactSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact453 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(T0Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(T1Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(T2Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(T25Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact469
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(RegularSpace (sp10)) :=
  propLogic74 _ _ _ _ _ fact453 Shared00.fact735 Shared00.fact743 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact472
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(NormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact475 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact477
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact479 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact453 Shared00.fact735 fact456 Shared00.fact727
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact453 Shared00.fact735 fact458 Shared00.fact742
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact459 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : LocallyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact453 Shared00.fact735 fact558 Shared00.fact736
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ fact453 Shared00.fact735 Shared00.fact737
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact486
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

private theorem fact1488 : TopologyByExample.SemiregularSpace
    TopologyByExample.HewittStarIndiscreteTail :=
  propLogic4 _ _ fact454 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

private theorem fact1489 : ¬(ExtremallyDisconnected TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic8 _ _ _ fact1488 fact500 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-semiregular-implies-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

private theorem fact1490 : ¬(PreirreducibleSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact1489 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

private theorem fact1491 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact475 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic141 _ _ _ _ fact458 fact1490 fact1491 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1493 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone := by
  have h3210 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone :=
    TopologyByExample.OpcHewittCondensedBernsteinCone.nontrivial
  exact h3210

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h3211 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone := condition1493
  propLogic69 _ _ _ _ _ _ fact453 Shared00.fact735 fact456 Shared00.fact727 fact1492
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact1494 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : TopologyByExample.StronglyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact453 Shared00.fact735 fact455 Shared00.fact726
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact494
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact496
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact498
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact500 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact502 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact493 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact505 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact507
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact453 Shared00.fact735 fact1132 Shared00.fact730
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(CompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact453 Shared00.fact735 fact510 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(ParacompactSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact453 Shared00.fact735 fact512 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : T0Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact219 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : T1Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact209 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(T2Space (sp20)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(T25Space (sp20)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(RegularSpace (sp20)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(NormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : PreconnectedSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact203 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact188 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic71 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : LocallyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact197 Shared01.fact296
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  have _h3272 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact203 Shared01.fact288
    Shared03.fact212 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact191 Shared01.fact281
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(DiscreteTopology (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact204 fact987
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(CompactSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(ParacompactSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 Shared01.fact294 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(T0Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact453 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(T1Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact453 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(T2Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact453 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(T25Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact211 fact453 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : RegularSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact190 fact454
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(NormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact201 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : PreconnectedSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact203 fact456
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact188 fact458
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic71 _ _ _ _ _ Shared03.fact211 fact453 fact459 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : LocallyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact197 fact558
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h3333 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := condition488
  propLogic69 _ _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact203 fact456 Shared03.fact212
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact1554 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : TopologyByExample.StronglyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact191 fact455
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(DiscreteTopology (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact204 fact1132
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(CompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(ParacompactSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact211 fact453 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedBernsteinCone))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : T0Space (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact291 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : T1Space (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact271 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(T2Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact267
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(T25Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact284
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(RegularSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact279
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(NormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact275
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact276
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact290
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : PreconnectedSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact280 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact289 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic71 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : LocallyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact288 Shared01.fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : LocallyPathConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact285 Shared01.fact295
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h3394 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact280 Shared01.fact288
    Shared03.fact287 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact1584 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : TopologyByExample.StronglyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact270 Shared01.fact281
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact286
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact293
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact295
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact296
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact294
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(DiscreteTopology (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact282
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact268
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact269
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact281 fact987
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(CompactSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact266
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(ParacompactSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact294 Shared03.fact265
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic196 _ _ _ fact462 fact477 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(T0Space (sp40)) :=
  propLogic186 _ _ _ _ _ fact606 Shared01.fact114 fact612 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(T1Space (sp40)) :=
  propLogic186 _ _ _ _ _ fact606 Shared01.fact114 fact614 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(T2Space (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact90 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(T25Space (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic192 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(RegularSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic192 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(NormalSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact101 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic192 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarIndiscreteLoop))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittStarIndiscreteLoop))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : PreconnectedSpace (sp40) :=
  propLogic185 _ _ _ _ _ fact606 Shared01.fact114 fact625 Shared01.fact107
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic184 _ _ _ _ _ fact606 Shared01.fact114 fact628 Shared01.fact120
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : TopologyByExample.ArcConnectedSpace (sp40) :=
  propLogic185 _ _ _ _ _ fact606 Shared01.fact114 fact627 Shared01.fact87
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : LocallyConnectedSpace (sp40) :=
  propLogic184 _ _ _ _ _ fact606 Shared01.fact114 fact631 Shared01.fact117
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarIndiscreteLoop))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : LocallyPathConnectedSpace (sp40) :=
  propLogic184 _ _ _ _ _ fact606 Shared01.fact114 fact608 Shared01.fact118
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic186 _ _ _ _ _ fact606 Shared01.fact114 fact609
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  have _h3457 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := condition635
  propLogic110 _ _ _ _ _ _ fact606 Shared01.fact114 fact625 Shared01.fact107 Shared01.fact115
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1615 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : TopologyByExample.StronglyConnectedSpace (sp40) :=
  propLogic184 _ _ _ _ _ fact606 Shared01.fact114 fact624 Shared01.fact94
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarIndiscreteLoop))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittStarIndiscreteLoop))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(DiscreteTopology (sp40)) :=
  propLogic192 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic191 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic192 _ _ _ _ _ fact606 Shared01.fact114 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic185 _ _ _ _ _ fact606 Shared01.fact114 fact1097 Shared01.fact110
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(CompactSpace (sp40)) :=
  propLogic187 _ _ _ _ _ fact606 Shared01.fact114 fact1100 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(ParacompactSpace (sp40)) :=
  propLogic186 _ _ _ _ _ fact606 Shared01.fact114 fact1102 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic66 _ _ _ fact627 fact1089 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

private theorem fact1630 : ¬(PreirreducibleSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic38 _ _ _ fact607 fact1059 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic141 _ _ _ _ fact628 fact1630 fact1063 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(T0Space (sp3)) :=
  propLogic74 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact694
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(T1Space (sp3)) :=
  propLogic74 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact695
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(T2Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(T25Space (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittTelophase)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(RegularSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(NormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact284
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact288 Shared01.fact674
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact297 Shared01.fact688
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : LocallyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact296 Shared01.fact683
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : LocallyPathConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact295 Shared01.fact684
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : TopologyByExample.LocallyArcConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact282 Shared01.fact682
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h3524 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact288 Shared01.fact674
    Shared01.fact681 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact1648 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : TopologyByExample.StronglyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact281 Shared01.fact693
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HewittTelophase))
    (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(DiscreteTopology (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared01.fact294 Shared01.fact679 fact987 Shared01.fact676
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittTelophase)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(CompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(ParacompactSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact679 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTelophase)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : T0Space (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact302 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(T1Space (sp31)) :=
  propLogic74 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(T2Space (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(T25Space (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(RegularSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(NormalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact284
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : PreconnectedSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact288 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact297 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : LocallyConnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact296 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : LocallyPathConnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact295 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : TopologyByExample.LocallyArcConnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact282 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  have _h3585 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact288 Shared01.fact747
    Shared01.fact758 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact1678 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact281 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(DiscreteTopology (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared01.fact294 Shared01.fact757 fact987 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(CompactSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(ParacompactSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared01.fact294 Shared01.fact757 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.HewittTelophase)
    :=
  propLogic38 _ _ _ Shared01.fact282 Shared01.fact289 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittTelophase) :=
  propLogic1 _ _ fact1692 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ Shared00.fact463 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TotallySeparatedSpace TopologyByExample.InterlockingInterval) :=
  propLogic1 _ _ fact1249 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(DiscreteTopology TopologyByExample.InterlockingInterval) :=
  propLogic0 _ _ Shared01.fact691 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(T0Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact351
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(T1Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact352
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(T2Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact340
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(T25Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact341
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact342
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(RegularSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact339
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact328
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : NormalSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact216 Shared00.fact348
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact324
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic46 _ _ _ Shared02.fact539 Shared02.fact546
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1706
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : PreconnectedSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact182 Shared00.fact332
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic45 _ _ _ Shared02.fact539 Shared02.fact529
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact181 fact1709
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic44 _ _ _ Shared02.fact539 Shared02.fact518
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1711
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(LocallyConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared00.fact346
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic46 _ _ _ Shared02.fact539 Shared02.fact541
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1714
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic47 _ _ Shared02.fact539
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1716
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic196 _ _ _ fact1697 fact1705 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp28)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic47 _ _ Shared02.fact539
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)))

private theorem fact1720 : ¬(TopologyByExample.UltraconnectedSpace (sp63)) :=
  propLogic1 _ _ fact1719 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (sp63)))

private theorem fact1721 : ¬(TopologyByExample.UltraconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1720
    («conditional_rule.wedge-ultraconnected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic141 _ _ _ _ fact1710 fact1715 fact1721 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp28)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1719
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic47 _ _ Shared02.fact539
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1724
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic0 _ _ fact1724 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1726
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic1 _ _ Shared00.fact340 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1728
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic47 _ _ Shared02.fact539 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1730
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic0 _ _ Shared00.fact351 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1732
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ Shared00.fact346 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(DiscreteTopology (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1734
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ Shared00.fact339 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1736
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact1736 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact343 fact1738
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact188 Shared00.fact336
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(CompactSpace (sp28)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ParacompactSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact343 Shared01.fact221 Shared00.fact350
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : T0Space (sp62) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact538 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(T1Space (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(T2Space (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(T25Space (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(RegularSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : NormalSpace (sp62) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact544 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : PreconnectedSpace (sp62) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact530 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : TopologyByExample.PathPreconnectedSpace (sp62) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact529 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic8 _ _ _ fact1754 fact1759 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp62)))

private theorem fact1761 : ¬(TopologyByExample.UltraconnectedSpace (sp62)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared01.fact73
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic141 _ _ _ _ fact1754 fact1757 fact1761 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp62)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(DiscreteTopology (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact533 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(CompactSpace (sp62)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ParacompactSpace (sp62) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact68 Shared02.fact545 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y := (ℝ)))

private theorem fact1774 : TopologyByExample.HasClosedPoint (sp70) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : T0Space (sp37) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact81 Shared01.fact1057
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(T1Space (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact1064 («conditional_rule.wedge-t1» (X
    := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(T2Space (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact931 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(T25Space (sp70)) :=
  propLogic107 _ _ Shared02.fact554 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(T25Space (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1778 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic107 _ _ Shared02.fact537 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1774 fact1780
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(RegularSpace (sp70)) :=
  propLogic32 _ _ Shared02.fact526 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(RegularSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1782 («conditional_rule.wedge-regular» (X :=
    (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic107 _ _ Shared02.fact527 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1774 fact1784
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : NormalSpace (sp70) :=
  propLogic80 _ _ _ Shared02.fact544 Shared02.fact532
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : NormalSpace (sp37) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact216 fact1786
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic32 _ _ Shared02.fact524 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1774 fact1788
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic13 _ _ Shared02.fact546 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1790
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : PreconnectedSpace (sp37) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact182 Shared01.fact1045
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : TopologyByExample.PathPreconnectedSpace (sp37) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact181 Shared01.fact1044
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : TopologyByExample.ArcConnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : TopologyByExample.ArcConnectedSpace (sp37) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact78 fact1794
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact1051
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic32 _ _ Shared02.fact541
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1797
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1797 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1799
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic8 _ _ _ fact1793 fact1801 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp37)))

private theorem fact1803 : ¬(TopologyByExample.UltraconnectedSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact73
    («conditional_rule.wedge-ultraconnected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic141 _ _ _ _ fact1793 fact1798 fact1803 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp37)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared00.fact962
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared00.fact961
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared00.fact963
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact237
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact79
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(DiscreteTopology (sp37)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact191
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic32 _ _ Shared02.fact543 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1774 fact1811 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic32 _ _ Shared02.fact523
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1774 fact1813
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact188 Shared01.fact1049
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(CompactSpace (sp37)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ParacompactSpace (sp37) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1774 Shared01.fact221 Shared01.fact1053
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(T1Space (sp75)) :=
  have _h3867 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(T1Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1818 («conditional_rule.wedge-t1» (X :=
    (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(T2Space (sp75)) :=
  have _h3872 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(T2Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1820 («conditional_rule.wedge-t2» (X :=
    (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(T25Space (sp75)) :=
  have _h3877 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(T25Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1822 («conditional_rule.wedge-urysohn» (X :=
    (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  have _h3882 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact157 Shared02.fact121 fact1824
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(RegularSpace (sp75)) :=
  have _h3887 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(RegularSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1826 («conditional_rule.wedge-regular» (X :=
    (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(CompletelyRegularSpace (sp75)) :=
  have _h3892 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic187 _ _ _ _ _ fact157 Shared02.fact121 fact1828
    («conditional_rule.wedge-completely-regular» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(PerfectlyNormalSpace (sp75)) :=
  have _h3897 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1830
    («conditional_rule.wedge-perfectly-normal» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic8 _ _ _ fact182 fact1832 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  have _h3906 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1834
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(DiscreteTopology (sp7)) :=
  propLogic192 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  have _h3921 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact1841 («conditional_rule.wedge-metrizable» (X
    := (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic192 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact1844 : TopologyByExample.CountablyParacompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic3 _ _ fact1844 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic185 _ _ _ _ _ fact157 Shared02.fact121 fact1845 Shared02.fact115
    («conditional_rule.wedge-countably-metacompact» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(CompactSpace (sp7)) :=
  propLogic192 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ParacompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ParacompactSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact157 Shared02.fact121 fact1848 Shared02.fact107
    («conditional_rule.wedge-paracompact» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : T0Space (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact81 Shared03.fact861
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(T1Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact862
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(T2Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact863
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(T25Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact867
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(RegularSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact859
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact844
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : NormalSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact216 Shared03.fact855
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact843
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact858
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : PreconnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact182 Shared03.fact845
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact181 Shared03.fact857
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : TopologyByExample.ArcConnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact78 Shared03.fact840
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : LocallyConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact207 Shared03.fact852
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : LocallyPathConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact206 Shared03.fact853
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic8 _ _ _ fact1861 fact1866 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic8 _ _ _ fact1863 fact1866 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact865
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact864
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact866
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact868
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact860
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(DiscreteTopology (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact848
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact854
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared03.fact842
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact188 Shared03.fact847
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(CompactSpace (sp23)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ParacompactSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact850 Shared01.fact221 Shared03.fact856
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(T0Space (sp54)) :=
  propLogic93 _ _ _ Shared01.fact694 («conditional_rule.sum-t0» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(T1Space (sp54)) :=
  propLogic93 _ _ _ Shared01.fact695 («conditional_rule.sum-t1» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(T2Space (sp54)) :=
  propLogic93 _ _ _ Shared01.fact696 («conditional_rule.sum-t2» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(T25Space (sp54)) :=
  propLogic93 _ _ _ Shared01.fact700 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact678 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(RegularSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact690 («conditional_rule.sum-regular» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact673 («conditional_rule.sum-completely-regular» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : NormalSpace (sp54) :=
  propLogic137 _ _ _ Shared02.fact268 Shared01.fact686 («conditional_rule.sum-normal» (X := (ℕ)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact672 («conditional_rule.sum-completely-normal» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact689 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (sp61)))

private theorem fact1890 : ExtremallyDisconnected (sp61) :=
  propLogic231 _ _ Shared01.fact160 («conditional_rule.open-extension-extremally-disconnected» (X
    := (TopologyByExample.InterlockingInterval)))

private theorem fact1891 : ExtremallyDisconnected (sp54) :=
  propLogic137 _ _ _ Shared02.fact260 fact1890 («conditional_rule.sum-extremally-disconnected» (X
    := (ℕ)) (Y := (sp61)))

private theorem fact1892 : ¬(PreirreducibleSpace (sp54)) :=
  propLogic176 _ _ _ Shared02.fact263 («conditional_rule.sum-hyperconnected-summands» (X := (ℕ)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(PreconnectedSpace (sp54)) :=
  propLogic12 _ _ _ fact1891 fact1892 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  propLogic1 _ _ fact1893 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact1894 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : LocallyConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared02.fact265 Shared01.fact683 («conditional_rule.sum-locally-connected» (X
    := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : LocallyPathConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared02.fact266 Shared01.fact684
    («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : TopologyByExample.LocallyArcConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared02.fact264 Shared01.fact682
    («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic196 _ _ _ fact1880 fact1888 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp54)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  propLogic176 _ _ _ Shared03.fact707 («conditional_rule.sum-strongly-connected-summands» (X :=
    (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic8 _ _ _ fact1896 fact1900 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact698 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ))
    (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact697 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact699 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact701 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact692 («conditional_rule.sum-scattered» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(DiscreteTopology (sp54)) :=
  propLogic93 _ _ _ Shared01.fact677 («conditional_rule.sum-discrete» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact685 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic93 _ _ _ Shared01.fact668 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact688 Shared01.fact676
    («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(CompactSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ParacompactSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact699 Shared01.fact687 («conditional_rule.sum-paracompact» (X :=
    (ℕ)) (Y := (sp61)))

private theorem condition1913 : Nonempty TopologyByExample.KhalimskyLine := by
  have h4065 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h4065

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(T0Space (sp71)) :=
  have _h4066 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4067 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(T1Space (sp71)) :=
  have _h4070 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4071 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(T2Space (sp71)) :=
  have _h4074 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4075 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(T25Space (sp71)) :=
  have _h4078 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4079 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  have _h4082 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4083 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(RegularSpace (sp71)) :=
  have _h4086 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4087 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(CompletelyRegularSpace (sp71)) :=
  have _h4090 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4091 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(NormalSpace (sp71)) :=
  have _h4094 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(CompletelyNormalSpace (sp71)) :=
  have _h4097 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared03.fact532 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(PerfectlyNormalSpace (sp71)) :=
  have _h4100 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared03.fact547 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : PreconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared03.fact524 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : TopologyByExample.PathPreconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared03.fact546 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : TopologyByExample.ArcConnectedSpace (sp71) :=
  propLogic232 _ _ _ _ Shared03.fact546 Shared02.fact875 Shared00.fact427
    («conditional_rule.product-path-connected-large-indiscrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : LocallyConnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared03.fact545 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.KhalimskyLine))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : LocallyPathConnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared03.fact544 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : TopologyByExample.LocallyArcConnectedSpace (sp71) :=
  propLogic233 _ _ _ _ Shared03.fact544 Shared02.fact875 Shared00.fact427
    («conditional_rule.product-locally-path-connected-large-indiscrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic167 _ _ _ Shared03.fact518 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact1930 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : TopologyByExample.StronglyConnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared03.fact526 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.KhalimskyLine))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  have _h4121 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4122 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TotallyDisconnectedSpace (sp71)) :=
  have _h4125 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4126 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TotallySeparatedSpace (sp71)) :=
  have _h4129 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4130 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(ZeroDimensionalSpace (sp71)) :=
  have _h4133 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4134 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  have _h4137 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4138 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(DiscreteTopology (sp71)) :=
  have _h4141 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared03.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  have _h4144 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4145 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  have _h4148 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4149 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic172 _ _ _ _ _ Shared03.fact537 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(CompactSpace (sp71)) :=
  have _h4154 : Nonempty TopologyByExample.KhalimskyLine := condition1913
  have _h4155 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ParacompactSpace (sp71) :=
  propLogic126 _ _ _ Shared03.fact523 Shared00.fact428
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(T0Space (sp33)) :=
  propLogic93 _ _ _ Shared00.fact351 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(T1Space (sp33)) :=
  propLogic93 _ _ _ Shared00.fact352 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(T2Space (sp33)) :=
  propLogic93 _ _ _ Shared00.fact340 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ¬(T25Space (sp33)) :=
  propLogic93 _ _ _ Shared00.fact341 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic93 _ _ _ Shared00.fact342 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(RegularSpace (sp33)) :=
  propLogic93 _ _ _ Shared00.fact339 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic93 _ _ _ Shared00.fact328 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : NormalSpace (sp33) :=
  propLogic137 _ _ _ Shared02.fact544 Shared00.fact348 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic93 _ _ _ Shared00.fact324 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic93 _ _ _ fact1706 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

private theorem condition1954 : Nonempty (sp63) := by
  have h4181 : Nonempty (sp63) := inferInstance
  exact h4181

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(PreconnectedSpace (sp33)) :=
  have _h4180 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4182 : Nonempty (sp63) := condition1954
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h4185 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4186 : Nonempty (sp63) := condition1954
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.IntegerBroom))
    (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact1956 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic93 _ _ _ Shared00.fact346 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic93 _ _ _ fact1714 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic93 _ _ _ fact1716 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic0 _ _ fact1955 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact1961 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h4201 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4202 : Nonempty (sp63) := condition1954
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic93 _ _ _ fact1724 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic93 _ _ _ fact1726 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic93 _ _ _ fact1728 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic93 _ _ _ fact1730 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic93 _ _ _ fact1732 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(DiscreteTopology (sp33)) :=
  propLogic93 _ _ _ fact1734 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic93 _ _ _ fact1736 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic93 _ _ _ fact1738 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic137 _ _ _ Shared02.fact533 Shared00.fact336
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : CompactSpace (sp33) :=
  propLogic137 _ _ _ Shared02.fact522 Shared00.fact322 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ParacompactSpace (sp33) :=
  propLogic137 _ _ _ Shared02.fact545 Shared00.fact350 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : T0Space (sp65) :=
  propLogic178 _ _ Shared02.fact538 Shared02.fact538 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(T1Space (sp65)) :=
  propLogic179 _ _ Shared02.fact548 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(T2Space (sp65)) :=
  propLogic179 _ _ Shared02.fact550 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(T25Space (sp65)) :=
  propLogic179 _ _ Shared02.fact554 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact537 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(RegularSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact526 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact527 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : NormalSpace (sp65) :=
  propLogic178 _ _ Shared02.fact544 Shared02.fact544 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact524 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact546 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(PreconnectedSpace (sp65)) :=
  have _h4247 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4248 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h4251 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4252 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.IntegerBroom))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1986 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1985 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1991 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h4267 : Nonempty TopologyByExample.IntegerBroom := condition1320
  have _h4268 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact552 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact551 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact553 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact555 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact547 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(DiscreteTopology (sp65)) :=
  propLogic179 _ _ Shared02.fact535 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact543 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic179 _ _ Shared02.fact523 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic178 _ _ Shared02.fact533 Shared02.fact533 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : CompactSpace (sp65) :=
  propLogic178 _ _ Shared02.fact522 Shared02.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ParacompactSpace (sp65) :=
  propLogic178 _ _ Shared02.fact545 Shared02.fact545 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : T0Space (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact538 Shared01.fact1057
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(T1Space (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact548 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(T2Space (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact550 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(T25Space (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(RegularSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : NormalSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact544 fact1786
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : PreconnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact530 Shared01.fact1045
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact529 Shared01.fact1044
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(LocallyConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 fact1774 Shared01.fact1054
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic8 _ _ _ fact2016 fact2021 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp9)))

private theorem fact2023 : ¬(TopologyByExample.UltraconnectedSpace (sp70)) :=
  propLogic1 _ _ Shared01.fact1054 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X := (sp70)))

private theorem fact2024 : ¬(TopologyByExample.UltraconnectedSpace (sp9)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 fact1774 fact2023 («conditional_rule.wedge-ultraconnected»
    (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic141 _ _ _ _ fact2016 fact2019 fact2024 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp9)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(DiscreteTopology (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact533 Shared01.fact1049
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : CompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact522 Shared01.fact1043
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ParacompactSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1774 Shared02.fact545 Shared01.fact1053
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(T0Space (sp38)) :=
  propLogic47 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(T1Space (sp38)) :=
  propLogic1 _ _ fact2037 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp38)))

private theorem fact2039 : WeaklyLocallyCompactSpace (sp70) :=
  propLogic105 _ _ Shared02.fact522 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.IntegerBroom)))

private theorem fact2040 : WeaklyLocallyCompactSpace (sp38) :=
  propLogic45 _ _ _ fact1774 fact2039
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(RegularSpace (sp38)) :=
  propLogic46 _ _ _ fact1774 fact1782 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(T2Space (sp38)) :=
  propLogic39 _ _ _ fact2040 fact2041 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(T25Space (sp38)) :=
  propLogic1 _ _ fact2042 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic0 _ _ fact2043 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic44 _ _ _ fact1774 fact1784 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : NormalSpace (sp38) :=
  propLogic45 _ _ _ fact1774 fact1786 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic44 _ _ _ fact1774 fact1788 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic46 _ _ _ fact1774 fact1790 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : PreconnectedSpace (sp38) :=
  propLogic43 _ _ _ fact1774 Shared01.fact1045 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : TopologyByExample.PathPreconnectedSpace (sp38) :=
  propLogic45 _ _ _ fact1774 Shared01.fact1044
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : TopologyByExample.ArcConnectedSpace (sp38) :=
  propLogic43 _ _ _ fact1774 fact1794 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic46 _ _ _ fact1774 Shared01.fact1051
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic46 _ _ _ fact1774 fact1797
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic47 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic24 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2055 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  propLogic47 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic47 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2058 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic1 _ _ fact2042 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic47 _ _ fact1774 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic0 _ _ fact2037 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(DiscreteTopology (sp38)) :=
  propLogic0 _ _ fact2052 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic0 _ _ fact2041 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic0 _ _ fact2064 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic43 _ _ _ fact1774 Shared01.fact1049
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : CompactSpace (sp38) :=
  propLogic43 _ _ _ fact1774 Shared01.fact1043 («conditional_rule.indiscrete-loop-blowup-compact»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ParacompactSpace (sp38) :=
  propLogic45 _ _ _ fact1774 Shared01.fact1053
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ Shared01.fact1041 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic1 _ _ Shared01.fact1064 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic1 _ _ fact931 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h4427 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  have _h4430 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(DiscreteTopology (sp70)) :=
  propLogic0 _ _ fact1811 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(T0Space (sp12)) :=
  propLogic186 _ _ _ _ _ fact157 Shared03.fact337 fact158 («conditional_rule.wedge-t0» (X :=
    (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(T1Space (sp12)) :=
  propLogic186 _ _ _ _ _ fact157 Shared03.fact337 fact1818 («conditional_rule.wedge-t1» (X :=
    (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(T2Space (sp12)) :=
  propLogic186 _ _ _ _ _ fact157 Shared03.fact337 fact1820 («conditional_rule.wedge-t2» (X :=
    (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(T25Space (sp12)) :=
  propLogic186 _ _ _ _ _ fact157 Shared03.fact337 fact1822 («conditional_rule.wedge-urysohn» (X :=
    (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic187 _ _ _ _ _ fact157 Shared03.fact337 fact1824
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(RegularSpace (sp12)) :=
  propLogic186 _ _ _ _ _ fact157 Shared03.fact337 fact1826 («conditional_rule.wedge-regular» (X :=
    (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic187 _ _ _ _ _ fact157 Shared03.fact337 fact1828
    («conditional_rule.wedge-completely-regular» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : NormalSpace (sp12) :=
  propLogic184 _ _ _ _ _ fact157 Shared03.fact337 fact167 Shared03.fact363
    («conditional_rule.wedge-normal» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : CompletelyNormalSpace (sp12) :=
  propLogic185 _ _ _ _ _ fact157 Shared03.fact337 fact170 Shared03.fact344
    («conditional_rule.wedge-completely-normal» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : PreconnectedSpace (sp12) :=
  propLogic185 _ _ _ _ _ fact157 Shared03.fact337 fact174 Shared03.fact351
    («conditional_rule.wedge-connected» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic192 _ _ _ _ _ fact157 Shared03.fact337 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : LocallyConnectedSpace (sp12) :=
  propLogic184 _ _ _ _ _ fact157 Shared03.fact337 fact181 Shared00.fact178
    («conditional_rule.wedge-locally-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic62 _ _ Shared03.fact657 («conditional_rule.open-extension-dispersion-point» (X :=
    (WithTopology Bool ⊤)))

private theorem condition2092 : Nontrivial (OnePoint TopologyByExample.LongRay) := by
  have h4469 : Nontrivial (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h4469

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h4470 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition2092
  propLogic110 _ _ _ _ _ _ fact157 Shared03.fact337 fact174 Shared03.fact351 fact2091
    («conditional_rule.wedge-not-biconnected-left» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact2093 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(DiscreteTopology (sp12)) :=
  propLogic192 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic191 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic192 _ _ _ _ _ fact157 Shared03.fact337 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic185 _ _ _ _ _ fact157 Shared03.fact337 fact1845 Shared00.fact158
    («conditional_rule.wedge-countably-metacompact» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : CompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : CompactSpace (sp12) :=
  propLogic185 _ _ _ _ _ fact157 Shared03.fact337 fact2105 Shared00.fact141
    («conditional_rule.wedge-compact» (X := (sp75)) (Y := (OnePoint TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ParacompactSpace (sp12) :=
  propLogic184 _ _ _ _ _ fact157 Shared03.fact337 fact1848 Shared00.fact181
    («conditional_rule.wedge-paracompact» (X := (sp75)) (Y := (OnePoint
    TopologyByExample.LongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : T0Space (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1119 Shared03.fact861
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(T1Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact862
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(T2Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact863
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(T25Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact867
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(RegularSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact859
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact844
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : NormalSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1111 Shared03.fact855
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact843
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact858
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : PreconnectedSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1094 Shared03.fact845
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1113 Shared03.fact857
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : TopologyByExample.ArcConnectedSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1080 Shared03.fact840
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : LocallyConnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1109 Shared03.fact852
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : LocallyPathConnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1110 Shared03.fact853
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic8 _ _ _ fact2119 fact2124 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact2121 fact2124 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact865
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact864
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact866
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact868
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact860
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(DiscreteTopology (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact848
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact854
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared03.fact842
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1098 Shared03.fact847
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : CompactSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1085 Shared03.fact841
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ParacompactSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact850 Shared01.fact1112 Shared03.fact856
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(T0Space (sp49)) :=
  propLogic97 _ _ _ Shared01.fact694 («conditional_rule.sum-t0» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(T1Space (sp49)) :=
  propLogic97 _ _ _ Shared01.fact695 («conditional_rule.sum-t1» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(T2Space (sp49)) :=
  propLogic97 _ _ _ Shared01.fact696 («conditional_rule.sum-t2» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(T25Space (sp49)) :=
  propLogic97 _ _ _ Shared01.fact700 («conditional_rule.sum-urysohn» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact678 («conditional_rule.sum-functionally-hausdorff» (X := (Bool))
    (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(RegularSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact690 («conditional_rule.sum-regular» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact673 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : NormalSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact283 Shared01.fact686 («conditional_rule.sum-normal» (X := (Bool))
    (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact672 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact689 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (sp61)))

private theorem fact2148 : ExtremallyDisconnected (sp49) :=
  propLogic138 _ _ _ Shared00.fact278 fact1890 («conditional_rule.sum-extremally-disconnected» (X
    := (Bool)) (Y := (sp61)))

private theorem fact2149 : ¬(PreirreducibleSpace (sp49)) :=
  propLogic169 _ _ _ Shared00.fact279 («conditional_rule.sum-hyperconnected-summands» (X := (Bool))
    (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(PreconnectedSpace (sp49)) :=
  propLogic12 _ _ _ fact2148 fact2149 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  propLogic1 _ _ fact2150 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact2151 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : LocallyConnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact281 Shared01.fact683 («conditional_rule.sum-locally-connected» (X
    := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : LocallyPathConnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact282 Shared01.fact684
    («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : TopologyByExample.LocallyArcConnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact280 Shared01.fact682
    («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic196 _ _ _ fact2138 fact2146 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp49)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  propLogic169 _ _ _ Shared00.fact80 («conditional_rule.sum-strongly-connected-summands» (X :=
    (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic8 _ _ _ fact2153 fact2157 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact698 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact697 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact699 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact701 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact692 («conditional_rule.sum-scattered» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(DiscreteTopology (sp49)) :=
  propLogic97 _ _ _ Shared01.fact677 («conditional_rule.sum-discrete» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact685 («conditional_rule.sum-metrizable» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic97 _ _ _ Shared01.fact668 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact277 Shared01.fact676
    («conditional_rule.sum-countably-metacompact» (X := (Bool)) (Y := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : CompactSpace (sp61) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : CompactSpace (sp49) :=
  propLogic138 _ _ _ Shared01.fact842 fact2168 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ParacompactSpace (sp49) :=
  propLogic138 _ _ _ Shared00.fact284 Shared01.fact687 («conditional_rule.sum-paracompact» (X :=
    (Bool)) (Y := (sp61)))

private theorem fact2171 : ¬(T0Space ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4628 : Nonempty unitInterval := condition73
  have _h4629 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(T0Space (sp73)) :=
  propLogic157 _ _ _ fact2171 («conditional_rule.sum-t0» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2173 : ¬(T1Space ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4634 : Nonempty unitInterval := condition73
  have _h4635 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : ¬(T1Space (sp73)) :=
  propLogic157 _ _ _ fact2173 («conditional_rule.sum-t1» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2175 : ¬(T2Space ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4640 : Nonempty unitInterval := condition73
  have _h4641 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(T2Space (sp73)) :=
  propLogic157 _ _ _ fact2175 («conditional_rule.sum-t2» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2177 : ¬(T25Space ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4646 : Nonempty unitInterval := condition73
  have _h4647 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X := (unitInterval)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(T25Space (sp73)) :=
  propLogic157 _ _ _ fact2177 («conditional_rule.sum-urysohn» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2179 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ×
    (WithTopology (ℝ) ⊤))) :=
  have _h4652 : Nonempty unitInterval := condition73
  have _h4653 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic157 _ _ _ fact2179 («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval))
    (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2181 : RegularSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1091 Shared02.fact1149 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : RegularSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1091 fact2181 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2183 : CompletelyRegularSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1092 Shared02.fact1136 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (unitInterval)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : CompletelyRegularSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1092 fact2183 («conditional_rule.sum-completely-regular» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2185 : NormalSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact1085 Shared01.fact1091 Shared01.fact1116
    Shared02.fact1147 Shared00.fact441
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : NormalSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1111 fact2185 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2187 : CompletelyNormalSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  have _h4670 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic43 _ _ _ Shared02.fact875 Shared01.fact1090
    («conditional_rule.product-indiscrete-completely-normal» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : CompletelyNormalSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1090 fact2187 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2189 : PerfectlyNormalSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  have _h4675 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic45 _ _ _ Shared02.fact875 Shared01.fact1096
    («conditional_rule.product-indiscrete-perfectly-normal» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : PerfectlyNormalSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1096 fact2189 («conditional_rule.sum-perfectly-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem condition2191 : Nonempty ((unitInterval) × (WithTopology (ℝ) ⊤)) := by
  have h4681 : Nonempty unitInterval := condition73
  let : Nonempty unitInterval := h4681
  have h4682 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  let : Nonempty (WithTopology (ℝ) ⊤) := h4682
  have h4680 : Nonempty ((unitInterval) × (WithTopology (ℝ) ⊤)) := inferInstance
  exact h4680

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(PreconnectedSpace (sp73)) :=
  have _h4679 : Nonempty unitInterval := condition73
  have _h4683 : Nonempty ((unitInterval) × (WithTopology (ℝ) ⊤)) := condition2191
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y := ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h4686 : Nonempty unitInterval := condition73
  have _h4687 : Nonempty ((unitInterval) × (WithTopology (ℝ) ⊤)) := condition2191
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2193 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

private theorem fact2195 : LocallyConnectedSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1109 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (unitInterval)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : LocallyConnectedSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1109 fact2195 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2197 : LocallyPathConnectedSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1110 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : LocallyPathConnectedSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1110 fact2197 («conditional_rule.sum-locally-path-connected» (X
    := (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2199 : TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ×
    (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1081 Shared02.fact873 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (unitInterval)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : TopologyByExample.LocallyArcConnectedSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1081 fact2199 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact2192 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

private theorem fact2202 : BaireSpace unitInterval :=
  propLogic5 _ _ _ Shared01.fact1095 Shared01.fact1091 (fun _ _ ↦
    «conditional_rule.countably-compact-regular-implies-baire» (X := (unitInterval)))

private theorem fact2203 : ¬(TopologyByExample.HasIsolatedPoint unitInterval) :=
  propLogic54 _ _ _ _ Shared01.fact1094 Shared01.fact1105 Shared01.fact1117 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X := (unitInterval)))

private theorem fact2204 : ¬(TopologyByExample.HasCountableDispersionSet ((unitInterval) ×
    (WithTopology (ℝ) ⊤))) :=
  have _h4712 : Nonempty unitInterval := condition73
  have _h4713 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic234 _ _ _ _ _ _ _ _ _ _ _ _ _ fact2202 Shared01.fact1105 fact2203 Shared00.fact458
    («conditional_rule.product-cds-polish-clauses» (X := (unitInterval)) (Y := (WithTopology (ℝ)
    ⊤)))

private theorem fact2205 : ¬(TopologyByExample.HasCountableDispersionSet (sp73)) :=
  propLogic157 _ _ _ fact2204 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact2205 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h4718 : Nonempty unitInterval := condition73
  have _h4719 : Nonempty ((unitInterval) × (WithTopology (ℝ) ⊤)) := condition2191
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2208 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ×
    (WithTopology (ℝ) ⊤))) :=
  have _h4723 : Nonempty unitInterval := condition73
  have _h4724 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic157 _ _ _ fact2208 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2210 : ¬(TotallyDisconnectedSpace ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4729 : Nonempty unitInterval := condition73
  have _h4730 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic157 _ _ _ fact2210 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2212 : ¬(TotallySeparatedSpace ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4735 : Nonempty unitInterval := condition73
  have _h4736 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic157 _ _ _ fact2212 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2214 : ¬(ZeroDimensionalSpace ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4741 : Nonempty unitInterval := condition73
  have _h4742 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic68 _ _ _ Shared01.fact1124 («conditional_rule.product-zero-dimensional» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic157 _ _ _ fact2214 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2216 : ¬(TopologyByExample.ScatteredSpace ((unitInterval) × (WithTopology (ℝ)
    ⊤))) :=
  have _h4747 : Nonempty unitInterval := condition73
  have _h4748 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X := (unitInterval)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic157 _ _ _ fact2216 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2218 : ¬(DiscreteTopology ((unitInterval) × (WithTopology (ℝ) ⊤))) :=
  have _h4753 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact1083 («conditional_rule.product-discrete-first-factor» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(DiscreteTopology (sp73)) :=
  propLogic157 _ _ _ fact2218 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2220 : ¬(TopologicalSpace.MetrizableSpace ((unitInterval) × (WithTopology (ℝ)
    ⊤))) :=
  have _h4758 : Nonempty unitInterval := condition73
  have _h4759 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X := (unitInterval))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic157 _ _ _ fact2220 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2222 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ×
    (WithTopology (ℝ) ⊤))) :=
  have _h4764 : Nonempty unitInterval := condition73
  have _h4765 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic93 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic157 _ _ _ fact2222 («conditional_rule.sum-completely-metrizable» (X := (unitInterval))
    (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2224 : TopologyByExample.CountablyMetacompactSpace ((unitInterval) ×
    (WithTopology (ℝ) ⊤)) :=
  propLogic95 _ _ _ _ _ Shared01.fact1085 Shared00.fact442
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (unitInterval)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1098 fact2224 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2226 : CompactSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic49 _ _ _ Shared01.fact1085 Shared00.fact428 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (unitInterval)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : CompactSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1085 fact2226 («conditional_rule.sum-compact» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

private theorem fact2228 : ParacompactSpace ((unitInterval) × (WithTopology (ℝ) ⊤)) :=
  propLogic101 _ _ _ Shared01.fact1085 Shared00.fact451
    («conditional_rule.product-compact-paracompact» (X := (unitInterval)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ParacompactSpace (sp73) :=
  propLogic158 _ _ _ Shared01.fact1112 fact2228 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := ((unitInterval) × (WithTopology (ℝ) ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(T0Space (sp78)) :=
  propLogic62 _ _ Shared02.fact1151 («conditional_rule.uniform-cone-t0» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(T1Space (sp78)) :=
  propLogic62 _ _ Shared02.fact1153 («conditional_rule.uniform-cone-t1» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(T2Space (sp78)) :=
  propLogic28 _ _ Shared02.fact1155 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(T25Space (sp78)) :=
  propLogic62 _ _ Shared02.fact1157 («conditional_rule.uniform-cone-urysohn» (X := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic62 _ _ Shared02.fact1140 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : RegularSpace (sp78) :=
  propLogic3 _ _ Shared02.fact1149 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : CompletelyRegularSpace (sp78) :=
  propLogic64 _ _ Shared02.fact1136 («conditional_rule.uniform-cone-completely-regular» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : NormalSpace (sp78) :=
  propLogic126 _ _ _ Shared02.fact1147 Shared00.fact441
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : PerfectlyNormalSpace (sp78) :=
  propLogic26 _ _ Shared02.fact1132 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : CompletelyNormalSpace (sp78) :=
  propLogic3 _ _ fact2238 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : TopologyByExample.PathPreconnectedSpace (sp78) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : PreconnectedSpace (sp78) :=
  propLogic3 _ _ fact2240 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : TopologyByExample.ArcConnectedSpace (sp78) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : LocallyConnectedSpace (sp78) :=
  propLogic3 _ _ Shared02.fact1143 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (WithTopology (ℝ) ⊤)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06
