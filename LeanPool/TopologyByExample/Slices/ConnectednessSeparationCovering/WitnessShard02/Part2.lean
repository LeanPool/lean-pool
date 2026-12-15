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
import LeanPool.TopologyByExample.Operators.ClosedExtension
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
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CollapsedErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompactCantorBiconnected
public import LeanPool.TopologyByExample.Spaces.CompactUltrafilterSpaces
public import LeanPool.TopologyByExample.Spaces.CompactUncountableStar
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DispersionDouble
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact57 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(NormalSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact51 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact55 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact76 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

private theorem condition1076 : Nonempty TopologyByExample.CofiniteRealChain := by
  have h2277 : Nonempty TopologyByExample.CofiniteRealChain := inferInstance
  exact h2277

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(PreconnectedSpace (sp42)) :=
  have _h2278 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2279 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h2282 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2283 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact1078 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : LocallyConnectedSpace (sp42) :=
  propLogic178 _ _ Shared03.fact75 Shared03.fact75 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : LocallyPathConnectedSpace (sp42) :=
  propLogic178 _ _ Shared03.fact74 Shared03.fact74 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : TopologyByExample.LocallyArcConnectedSpace (sp42) :=
  propLogic178 _ _ Shared03.fact73 Shared03.fact73 («conditional_rule.sum-locally-arc-connected» (X
    := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic0 _ _ fact1077 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact81 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic12 _ _ _ fact1067 fact1084 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h2300 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2301 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact80 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact82 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact61 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact78 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(DiscreteTopology (sp42)) :=
  propLogic179 _ _ Shared03.fact62 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact53 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact54 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic178 _ _ Shared03.fact59 Shared03.fact59 («conditional_rule.sum-countably-metacompact» (X
    := (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(CompactSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact44 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ParacompactSpace (sp42) :=
  propLogic178 _ _ Shared03.fact45 Shared03.fact45 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(T0Space (sp50)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(T1Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(T2Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(T25Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : RegularSpace (sp50) :=
  propLogic137 _ _ _ Shared03.fact821 fact906 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : CompletelyRegularSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact180 fact910 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : NormalSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact220 fact914 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : CompletelyNormalSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact179 fact913 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic93 _ _ _ fact919 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

private theorem condition1107 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h2345 : Nonempty ℝ := condition675
  let : Nonempty ℝ := h2345
  have h2346 : Nonempty (WithTopology Bool ⊤) := condition451
  let : Nonempty (WithTopology Bool ⊤) := h2346
  have h2344 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h2344

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(PreconnectedSpace (sp50)) :=
  have _h2347 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  have _h2348 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h2351 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  have _h2352 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact1109 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : LocallyConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact209 fact926 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : LocallyPathConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact210 fact895 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : TopologyByExample.LocallyArcConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact205 fact894 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic0 _ _ fact1108 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp50)))

private theorem fact1115 : ¬(TopologyByExample.HasCountableDispersionSet (sp50)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact1115 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h2369 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  have _h2370 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic0 _ _ fact919 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(DiscreteTopology TopologyByExample.CompactUncountableStar) :=
  propLogic0 _ _ fact1118 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic10 _ _ _ fact895 fact1119 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic93 _ _ _ fact1120 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TotallyDisconnectedSpace TopologyByExample.CompactUncountableStar) :=
  propLogic9 _ _ _ fact980 fact1119 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic93 _ _ _ fact1122 («conditional_rule.sum-totally-disconnected» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TotallySeparatedSpace TopologyByExample.CompactUncountableStar) :=
  propLogic1 _ _ fact1122 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic93 _ _ _ fact1124 («conditional_rule.sum-totally-separated» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(ZeroDimensionalSpace TopologyByExample.CompactUncountableStar) :=
  propLogic9 _ _ _ fact926 fact919 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic93 _ _ _ fact1126 («conditional_rule.sum-zero-dimensional» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic27 _ _ _ fact894 fact1119 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic93 _ _ _ fact1128 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(DiscreteTopology (sp50)) :=
  propLogic93 _ _ _ fact1119 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic93 _ _ _ fact1118 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic0 _ _ fact1118 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic93 _ _ _ fact1132 («conditional_rule.sum-completely-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact190 fact952 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(CompactSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ParacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact222 fact956 («conditional_rule.sum-paracompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : T0Space TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact887 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : T0Space (sp68) :=
  propLogic138 _ _ _ fact1137 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : T1Space (sp68) :=
  propLogic138 _ _ _ fact887 Shared01.fact67 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : T2Space (sp68) :=
  propLogic138 _ _ _ fact886 Shared01.fact44 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : T25Space TopologyByExample.CompactUncountableStar :=
  propLogic36 _ _ _ fact1137 fact906 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : T25Space (sp68) :=
  propLogic138 _ _ _ fact1141 Shared00.fact965 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUncountableStar :=
  propLogic6 _ _ _ fact910 fact1137 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic138 _ _ _ fact1143 Shared00.fact945 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : RegularSpace (sp68) :=
  propLogic138 _ _ _ fact906 Shared03.fact820 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : CompletelyRegularSpace (sp68) :=
  propLogic138 _ _ _ fact910 Shared03.fact819 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : NormalSpace (sp68) :=
  propLogic138 _ _ _ fact914 Shared01.fact216 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : CompletelyNormalSpace (sp68) :=
  propLogic138 _ _ _ fact913 Shared01.fact178 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic100 _ _ _ fact919 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(PreconnectedSpace (sp68)) :=
  have _h2437 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h2438 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h2441 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h2442 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact1151 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : LocallyConnectedSpace (sp68) :=
  propLogic138 _ _ _ fact926 Shared01.fact207 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : LocallyPathConnectedSpace (sp68) :=
  propLogic138 _ _ _ fact895 Shared01.fact206 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : TopologyByExample.LocallyArcConnectedSpace (sp68) :=
  propLogic138 _ _ _ fact894 Shared00.fact954 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic0 _ _ fact1150 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic100 _ _ _ fact1120 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic12 _ _ _ fact1139 fact1157 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h2459 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h2460 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic100 _ _ _ fact1122 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic100 _ _ _ fact1124 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic100 _ _ _ fact1126 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic100 _ _ _ fact1128 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(DiscreteTopology (sp68)) :=
  propLogic100 _ _ _ fact1119 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic100 _ _ _ fact1118 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic100 _ _ _ fact1132 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic138 _ _ _ fact952 Shared01.fact188 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(CompactSpace (sp68)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ParacompactSpace (sp68) :=
  propLogic138 _ _ _ fact956 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(T0Space (sp66)) :=
  have _h2483 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2484 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic97 _ _ _ Shared03.fact836 («conditional_rule.product-t0» (X := (CofiniteTopology ℝ)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(T1Space (sp66)) :=
  have _h2487 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2488 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic97 _ _ _ Shared01.fact229 («conditional_rule.product-t1» (X := (CofiniteTopology ℝ)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(T2Space (sp66)) :=
  have _h2491 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2492 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(T25Space (sp66)) :=
  have _h2495 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2496 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  have _h2499 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2500 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(RegularSpace (sp66)) :=
  have _h2503 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2504 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(CompletelyRegularSpace (sp66)) :=
  have _h2507 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2508 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(NormalSpace (sp66)) :=
  have _h2511 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(CompletelyNormalSpace (sp66)) :=
  have _h2514 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(PerfectlyNormalSpace (sp66)) :=
  have _h2517 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : PreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact107 Shared01.fact184 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : TopologyByExample.PathPreconnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact120 Shared01.fact223 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : TopologyByExample.ArcConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact87 Shared03.fact812 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : LocallyConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact117 Shared01.fact209 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : LocallyPathConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact118 Shared01.fact210 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (ℝ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : TopologyByExample.LocallyArcConnectedSpace (sp66) :=
  propLogic5 _ _ _ Shared01.fact116 Shared01.fact205 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared01.fact227
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact1186 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h2536 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2537 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic97 _ _ _ Shared01.fact226 («conditional_rule.product-strongly-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  have _h2540 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2541 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TotallyDisconnectedSpace (sp66)) :=
  have _h2544 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2545 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TotallySeparatedSpace (sp66)) :=
  have _h2548 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2549 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(ZeroDimensionalSpace (sp66)) :=
  have _h2552 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2553 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  have _h2556 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2557 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(DiscreteTopology (sp66)) :=
  have _h2560 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  have _h2563 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2564 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  have _h2567 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2568 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic99 _ _ _ _ _ Shared01.fact89 Shared01.fact190
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℝ)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(CompactSpace (sp66)) :=
  have _h2573 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h2574 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1107
  propLogic97 _ _ _ Shared01.fact172 («conditional_rule.product-compact» (X := (CofiniteTopology
    ℝ)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ParacompactSpace (sp66) :=
  propLogic101 _ _ _ Shared01.fact89 Shared01.fact222
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℝ)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : T0Space (sp52) :=
  propLogic105 _ _ Shared03.fact79 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : T1Space (sp52) :=
  propLogic105 _ _ Shared03.fact48 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(T2Space (sp52)) :=
  propLogic32 _ _ Shared03.fact52 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(T25Space (sp52)) :=
  propLogic107 _ _ Shared03.fact83 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic107 _ _ Shared03.fact65 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(RegularSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact77 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic107 _ _ Shared03.fact57 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(NormalSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact51 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact55 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic13 _ _ Shared03.fact76 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : PreconnectedSpace (sp52) :=
  propLogic3 _ _ fact1210 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : TopologyByExample.ArcConnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : LocallyConnectedSpace (sp52) :=
  propLogic4 _ _ Shared03.fact75 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : LocallyPathConnectedSpace (sp52) :=
  propLogic18 _ _ Shared03.fact74 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : TopologyByExample.LocallyArcConnectedSpace (sp52) :=
  propLogic18 _ _ Shared03.fact73 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  have _h2611 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1216 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h2616 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact53 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact1219 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic10 _ _ _ fact1214 fact1220 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic9 _ _ _ fact1211 fact1220 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact1202 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(ZeroDimensionalSpace (sp52)) :=
  have _h2629 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  have _h2632 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact54 («conditional_rule.uniform-cone-completely-metrizable-reflection»
    (X := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic105 _ _ Shared03.fact59 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(CompactSpace (sp52)) :=
  propLogic32 _ _ Shared03.fact44 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ParacompactSpace (sp52) :=
  propLogic14 _ _ Shared03.fact45 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.CofiniteRealChain)))

private theorem condition1230 : Nonempty (sp39) := by
  have h2643 : Nonempty (sp39) := inferInstance
  exact h2643

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1231 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h2646 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h2646
  have h2645 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h2646
    exact (inferInstance))
  exact h2645

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(T0Space (sp18)) :=
  have _h2644 : Nonempty (sp39) := condition1230
  have _h2647 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(T1Space (sp18)) :=
  have _h2650 : Nonempty (sp39) := condition1230
  have _h2651 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(T2Space (sp18)) :=
  have _h2654 : Nonempty (sp39) := condition1230
  have _h2655 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(T25Space (sp18)) :=
  have _h2658 : Nonempty (sp39) := condition1230
  have _h2659 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  have _h2662 : Nonempty (sp39) := condition1230
  have _h2663 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : RegularSpace (sp18) :=
  propLogic5 _ _ _ fact970 Shared02.fact1149 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : CompletelyRegularSpace (sp18) :=
  propLogic5 _ _ _ fact972 Shared02.fact1136 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (sp39)) (Y := (WithTopology (ℝ)
    ⊤)))

private theorem fact1239 : TopologyByExample.CountablyParacompactSpace (sp39) :=
  propLogic3 _ _ fact1003 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : NormalSpace (sp18) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact974 fact1239 Shared00.fact428 Shared02.fact1149
    Shared00.fact454 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : CompletelyNormalSpace (sp18) :=
  have _h2674 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic43 _ _ _ Shared02.fact875 fact976
    («conditional_rule.product-indiscrete-completely-normal» (X := (sp39)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(PerfectlyNormalSpace (sp18)) :=
  have _h2677 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ fact978 («conditional_rule.product-perfectly-normal-first-factor» (X := (sp39))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : PreconnectedSpace (sp18) :=
  propLogic5 _ _ _ fact981 Shared00.fact439 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic5 _ _ _ fact964 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic5 _ _ _ fact1049 Shared02.fact871 (fun _ _ ↦ «conditional_rule.product-arc-connected» (X
    := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : LocallyConnectedSpace (sp18) :=
  propLogic5 _ _ _ fact983 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : LocallyPathConnectedSpace (sp18) :=
  propLogic5 _ _ _ fact985 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (sp39)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : TopologyByExample.LocallyArcConnectedSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact894 Shared00.fact954
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : TopologyByExample.LocallyArcConnectedSpace (sp18) :=
  propLogic5 _ _ _ fact1248 Shared02.fact873 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(DiscreteTopology (sp39)) :=
  propLogic114 _ _ _ _ _ fact889 Shared01.fact68 fact1119 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

private theorem fact1251 : ¬(Subsingleton (sp39)) :=
  propLogic1 _ _ fact1250 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic167 _ _ _ fact1251 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact1252 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(IndiscreteTopology TopologyByExample.CompactUncountableStar) :=
  propLogic0 _ _ fact919 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic48 _ _ _ fact910 fact1254 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1255
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CompactUncountableStar))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  have _h2708 : Nonempty (sp39) := condition1230
  have _h2709 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ fact1256 («conditional_rule.product-strongly-connected» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  have _h2712 : Nonempty (sp39) := condition1230
  have _h2713 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TotallyDisconnectedSpace (sp18)) :=
  have _h2716 : Nonempty (sp39) := condition1230
  have _h2717 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X := (sp39))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TotallySeparatedSpace (sp18)) :=
  have _h2720 : Nonempty (sp39) := condition1230
  have _h2721 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X := (sp39)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1126 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(ZeroDimensionalSpace (sp18)) :=
  have _h2726 : Nonempty (sp39) := condition1230
  have _h2727 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ fact1261 («conditional_rule.product-zero-dimensional» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  have _h2730 : Nonempty (sp39) := condition1230
  have _h2731 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(DiscreteTopology (sp18)) :=
  have _h2734 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ fact1250 («conditional_rule.product-discrete-first-factor» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  have _h2737 : Nonempty (sp39) := condition1230
  have _h2738 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  have _h2741 : Nonempty (sp39) := condition1230
  have _h2742 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic172 _ _ _ _ _ fact999 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (sp39)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(CompactSpace (sp18)) :=
  have _h2747 : Nonempty (sp39) := condition1230
  have _h2748 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ fact1001 («conditional_rule.product-compact» (X := (sp39)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ParacompactSpace (sp18) :=
  propLogic126 _ _ _ fact1003 Shared00.fact428 («conditional_rule.product-paracompact-compact» (X
    := (sp39)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : T0Space (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact1137 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : T1Space (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact887 Shared01.fact67
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : T2Space (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact886 Shared01.fact44
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : T25Space (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact1141 Shared00.fact965
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : TopologyByExample.FunctionallyHausdorffSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact1143 Shared00.fact945
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1275 : Nontrivial TopologyByExample.CompactUncountableStar := by
  have h2763 : Nontrivial TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.nontrivial
  exact h2763

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  have _h2764 : Nontrivial TopologyByExample.CompactUncountableStar := condition1275
  propLogic69 _ _ _ _ _ _ fact889 Shared01.fact68 fact980 Shared01.fact182 Shared00.fact948
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact1276 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1120
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1122
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1124
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CompactUncountableStar))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1128 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact1118 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic114 _ _ _ _ _ fact889 Shared01.fact68 fact1132
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

private theorem fact1284 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : T1Space TopologyByExample.CollapsedErdosInfinity := inferInstance

private theorem condition1286 : Nonempty TopologyByExample.CollapsedErdosInfinity := by
  have h2785 : Nonempty TopologyByExample.CollapsedErdosInfinity := inferInstance
  exact h2785

private theorem fact1287 : TopologyByExample.HasClosedPoint
    TopologyByExample.CollapsedErdosInfinity :=
  have _h2786 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  propLogic3 _ _ fact1285 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : T0Space TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1285 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1289 : T0Space (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact806 fact1288
    («conditional_rule.wedge-t0» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : T0Space (sp7) :=
  propLogic151 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1003 fact1289
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(T1Space (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(T2Space (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1005 («conditional_rule.wedge-t2»
    (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(T25Space (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(RegularSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

private theorem fact1297 : ¬(NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact762
    («conditional_rule.wedge-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(NormalSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1297 («conditional_rule.wedge-normal» (X :=
    (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))

private theorem fact1299 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact763
    («conditional_rule.wedge-completely-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 fact1284 fact1299
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : TopologyByExample.HasDispersionPoint
    TopologyByExample.CollapsedErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1302 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : PreconnectedSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic4 _ _ fact1303 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1305 : PreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact766 fact1304
    («conditional_rule.wedge-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : PreconnectedSpace (sp7) :=
  propLogic152 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1020 fact1305
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : PerfectlyNormalSpace TopologyByExample.CollapsedErdosInfinity :=
    inferInstance

private theorem fact1308 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1307 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1309 : ¬(FirstCountableTopology TopologyByExample.CollapsedErdosInfinity) :=
    TopologyByExample.CollapsedErdosInfinity.not_firstCountableTopology

private theorem fact1310 : ¬(CountablyCompactSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic38 _ _ _ fact1307 fact1309 (fun _ _ ↦
    «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1311 : ¬(PreirreducibleSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic27 _ _ _ fact1308 fact1310 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1312 : ¬(SigmaCompactSpace TopologyByExample.CollapsedErdosInfinity) :=
    TopologyByExample.CollapsedErdosInfinity.not_sigmaCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(CompactSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic0 _ _ fact1312 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1314 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic10 _ _ _ fact1302 fact1313 (fun _ _ ↦
    «conditional_rule.ultraconnected-dispersion-implies-compact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic51 _ _ _ _ fact1302 fact1311 fact1314 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (h3 := h3))

private theorem fact1316 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))
    :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1287 fact1315
    («conditional_rule.wedge-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1316
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(LocallyConnectedSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic143 _ _ _ _ fact1285 fact1303 fact1311 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1320 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    ℚ) (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1287 fact1319
    («conditional_rule.wedge-locally-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1320
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic36 _ _ _ fact1285 fact1302 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic1 _ _ fact1309 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(DiscreteTopology TopologyByExample.CollapsedErdosInfinity) :=
  propLogic0 _ _ fact1323 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(LocallyPathConnectedSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic7 _ _ _ fact1322 fact1324 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1326 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1287 fact1325
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1326
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1031
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

private theorem fact1329 : T1Space (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact767 fact1285
    («conditional_rule.wedge-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1330 : TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic198 _ _ _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact767 fact1285 Shared03.fact787
    fact1302 («conditional_rule.wedge-dispersion-t1-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : TopologyByExample.HasDispersionPoint (sp7) :=
  propLogic199 _ _ _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1038 fact1329
    Shared01.fact1022 fact1330 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : TopologyByExample.BiconnectedSpace (sp7) :=
  propLogic3 _ _ fact1331 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : CompletelyNormalSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1307 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : NormalSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic4 _ _ fact1333 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic11 _ _ _ fact1334 fact1314 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1336 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))
    :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1287 fact1335
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1336
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1035
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1037
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1039
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ParacompactSpace TopologyByExample.CollapsedErdosInfinity :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic142 _ _ _ _ fact1342 fact1302 fact1313 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1344 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1287 fact1343 («conditional_rule.wedge-scattered» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic154 _ _ _ _ _ Shared01.fact1029 fact1284 fact1344 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(DiscreteTopology (sp7)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1026
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic153 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1013
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic156 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1014
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1308 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1350 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact769 fact1349
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic152 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1025 fact1350
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

private theorem fact1352 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1287 fact1313 («conditional_rule.wedge-compact» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(CompactSpace (sp7)) :=
  propLogic155 _ _ _ _ _ Shared01.fact1029 fact1284 fact1352 («conditional_rule.wedge-compact» (X
    := (Prop)) (Y := (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))

private theorem fact1354 : ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1287 Shared03.fact796 fact1342
    («conditional_rule.wedge-paracompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ParacompactSpace (sp7) :=
  propLogic151 _ _ _ _ _ Shared01.fact1029 fact1284 Shared01.fact1032 fact1354
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y := (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : T0Space (sp20) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact538 fact859
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(T1Space (sp20)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact548 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(T2Space (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact862 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(T25Space (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact864 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact866
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(RegularSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact716 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact719
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(NormalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact709 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact721
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact723
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : PreconnectedSpace (sp20) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact530 fact725
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact729 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact731 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact735
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

private theorem fact1371 : Cardinal.mk TopologyByExample.CofiniteNatChain < Cardinal.continuum :=
  propLogic3 _ _ fact714 (fun _ ↦ «conditional_rule.countable-implies-cardinality-less-than-c» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic48 _ _ _ fact1371 fact883 (fun _ h2 ↦
    «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X :=
    (TopologyByExample.CofiniteNatChain)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact1372
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

private theorem condition1374 : Nontrivial TopologyByExample.CofiniteNatChain := by
  have h2949 : Nontrivial TopologyByExample.CofiniteNatChain := inferInstance
  exact h2949

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  have _h2950 : Nontrivial TopologyByExample.CofiniteNatChain := condition1374
  propLogic110 _ _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact530 fact725 Shared02.fact540
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact1375 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact536 fact704
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TotallyDisconnectedSpace TopologyByExample.CofiniteNatChain) :=
  propLogic9 _ _ _ fact725 fact728 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact1379
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TotallySeparatedSpace TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact1379 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact1381
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact882
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.CofiniteNatChain) :=
  propLogic8 _ _ _ fact697 fact1379 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact1384 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(DiscreteTopology (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact883 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact699 fact874 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact884
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact533 fact749
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(CompactSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact699 fact706 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ParacompactSpace (sp20) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact699 Shared02.fact545 fact702
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : T0Space (sp49) :=
  propLogic5 _ _ _ Shared03.fact79 Shared02.fact538 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1393 : Nonempty TopologyByExample.IntegerBroom := by
  have h2988 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h2988

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(T1Space (sp49)) :=
  have _h2987 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2989 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(T2Space (sp49)) :=
  have _h2992 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2993 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact52 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(T25Space (sp49)) :=
  have _h2996 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h2997 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact83 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  have _h3000 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3001 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact65 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(RegularSpace (sp49)) :=
  have _h3004 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3005 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact77 («conditional_rule.product-regular» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(CompletelyRegularSpace (sp49)) :=
  have _h3008 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3009 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact57 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(NormalSpace (sp49)) :=
  have _h3012 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared03.fact51 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(CompletelyNormalSpace (sp49)) :=
  have _h3015 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared03.fact55 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(PerfectlyNormalSpace (sp49)) :=
  have _h3018 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared03.fact76 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : PreconnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared03.fact58 Shared02.fact530 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : TopologyByExample.PathPreconnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared03.fact68 Shared02.fact529 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : TopologyByExample.ArcConnectedSpace (sp49) :=
  propLogic130 _ _ _ _ Shared02.fact528 Shared03.fact43 Shared03.fact81
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(LocallyConnectedSpace (sp49)) :=
  have _h3027 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3028 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(LocallyPathConnectedSpace (sp49)) :=
  have _h3031 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3032 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1407 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic167 _ _ _ Shared03.fact64 Shared02.fact517
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1409 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : TopologyByExample.StronglyConnectedSpace (sp49) :=
  propLogic5 _ _ _ Shared03.fact46 Shared02.fact536 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  have _h3043 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3044 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact81 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TotallyDisconnectedSpace (sp49)) :=
  have _h3047 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3048 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact80 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TotallySeparatedSpace (sp49)) :=
  have _h3051 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3052 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact82 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(ZeroDimensionalSpace (sp49)) :=
  have _h3055 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3056 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact61 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  have _h3059 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3060 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact78 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(DiscreteTopology (sp49)) :=
  have _h3063 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared03.fact62 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  have _h3066 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3067 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact53 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  have _h3070 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3071 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact54 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic172 _ _ _ _ _ Shared03.fact59 Shared02.fact522
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(CompactSpace (sp49)) :=
  have _h3076 : Nonempty TopologyByExample.CofiniteRealChain := condition1076
  have _h3077 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared03.fact44 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ParacompactSpace (sp49) :=
  propLogic126 _ _ _ Shared03.fact45 Shared02.fact522
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(T0Space (sp57)) :=
  have _h3082 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3083 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(T1Space (sp57)) :=
  have _h3086 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3087 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(T2Space (sp57)) :=
  have _h3090 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3091 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact862 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(T25Space (sp57)) :=
  have _h3094 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3095 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact864 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h3098 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3099 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact866 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(RegularSpace (sp57)) :=
  have _h3102 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3103 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact716 («conditional_rule.product-regular» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h3106 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3107 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact719 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(NormalSpace (sp57)) :=
  have _h3110 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact709 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(CompletelyNormalSpace (sp57)) :=
  have _h3113 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact721 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h3116 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact723 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : PreconnectedSpace (sp57) :=
  propLogic5 _ _ _ fact725 Shared03.fact615 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h3121 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3122 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact729 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact1434 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : LocallyConnectedSpace (sp57) :=
  propLogic5 _ _ _ fact733 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(LocallyPathConnectedSpace (sp57)) :=
  have _h3129 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3130 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact735 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact1437 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic167 _ _ _ fact728 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact1439 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic5 _ _ _ fact704 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h3141 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3142 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h3145 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3146 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1379 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h3149 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3150 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1381 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h3153 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3154 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact882 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h3157 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3158 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1384 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(DiscreteTopology (sp57)) :=
  have _h3161 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact883 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h3164 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3165 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact874 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h3168 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3169 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact884 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic172 _ _ _ _ _ fact749 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(CompactSpace (sp57)) :=
  have _h3174 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3175 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact706 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ParacompactSpace (sp57) :=
  propLogic126 _ _ _ fact702 Shared03.fact689 («conditional_rule.product-paracompact-compact» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : T0Space (sp31) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact202 Shared03.fact533
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(T1Space (sp31)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(T2Space (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(T25Space (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(RegularSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(NormalSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : PreconnectedSpace (sp31) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact189 Shared03.fact524
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : LocallyConnectedSpace (sp31) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact199 Shared03.fact545
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic8 _ _ _ fact1466 fact1464 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic175 _ _ _ _ fact1454 fact1469 fact1461 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp31))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact177 Shared03.fact526
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(DiscreteTopology (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact191 Shared03.fact537
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(CompactSpace (sp31)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ParacompactSpace (sp31) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact539 Shared02.fact200 Shared03.fact523
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : T0Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact202 Shared03.fact79
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : T1Space (sp23) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact183 Shared03.fact48
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(T2Space (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(T25Space (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(RegularSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(NormalSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : PreconnectedSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact189 Shared03.fact58
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : LocallyConnectedSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact199 Shared03.fact75
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

private theorem condition1499 : Nontrivial TopologyByExample.CofiniteRealChain := by
  have h3272 : Nontrivial TopologyByExample.CofiniteRealChain := inferInstance
  exact h3272

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h3273 : Nontrivial TopologyByExample.CofiniteRealChain := condition1499
  propLogic69 _ _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact189 Shared03.fact58
    Shared02.fact196 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact1500 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : TopologyByExample.StronglyConnectedSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact177 Shared03.fact46
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(DiscreteTopology (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact191 Shared03.fact59
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(CompactSpace (sp23)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ParacompactSpace (sp23) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact67 Shared02.fact200 Shared03.fact45
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : T0Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact79 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(T1Space (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(T2Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact52
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(T25Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact83
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(RegularSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact77
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact51
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact58 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact68 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : TopologyByExample.ArcConnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact43 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : LocallyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact75 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : LocallyPathConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact74 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : TopologyByExample.LocallyArcConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact73 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h3334 : Nontrivial TopologyByExample.CofiniteRealChain := condition1499
  propLogic69 _ _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact58 Shared01.fact747
    Shared01.fact758 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact1530 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact46 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact59 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ParacompactSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared01.fact757 Shared03.fact45 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CofiniteRealChain) :=
  propLogic53 _ _ _ _ Shared03.fact48 Shared03.fact75 Shared03.fact69 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : T0Space (sp67) :=
  propLogic5 _ _ _ fact1288 Shared02.fact261 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : T1Space (sp67) :=
  propLogic5 _ _ _ fact1285 Shared02.fact274 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

private theorem fact1547 : R0Space TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1285 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : CompletelyRegularSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic5 _ _ _ fact1334 fact1547 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1549 : TopologicalSpace.SeparableSpace
    TopologyByExample.CollapsedErdosInfinity := inferInstance

private theorem fact1550 : TopologyByExample.MetacompactSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic3 _ _ fact1342 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1551 : LindelofSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic49 _ _ _ fact1549 fact1550 (fun _ _ ↦
    «conditional_rule.separable-metacompact-implies-lindelof» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1552 : TopologyByExample.RealcompactSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic117 _ _ _ _ fact1548 fact1288 fact1551 (fun _ _ _ ↦
    «conditional_rule.completely-regular-t0-lindelof-implies-realcompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : T2Space TopologyByExample.CollapsedErdosInfinity :=
  propLogic4 _ _ fact1552 (fun _ ↦ «conditional_rule.realcompact-implies-hausdorff» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : T2Space (sp67) :=
  propLogic5 _ _ _ fact1553 Shared02.fact273 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CollapsedErdosInfinity :=
  propLogic6 _ _ _ fact1548 fact1288 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : T25Space TopologyByExample.CollapsedErdosInfinity :=
  propLogic4 _ _ fact1555 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : T25Space (sp67) :=
  propLogic5 _ _ _ fact1556 Shared02.fact279 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : TopologyByExample.FunctionallyHausdorffSpace (sp67) :=
  propLogic5 _ _ _ fact1555 Shared02.fact262 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : RegularSpace TopologyByExample.CollapsedErdosInfinity :=
  propLogic4 _ _ fact1548 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : RegularSpace (sp67) :=
  propLogic5 _ _ _ fact1559 Shared03.fact703 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : CompletelyRegularSpace (sp67) :=
  propLogic5 _ _ _ fact1548 Shared03.fact679 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

private theorem condition1562 : Nonempty ℕ := by
  have h3398 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h3398
  have h3397 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h3398
    exact (inferInstance))
  exact h3397

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : NormalSpace (sp67) :=
  have _h3399 : Nonempty ℕ := condition1562
  propLogic45 _ _ _ Shared03.fact669 fact1334
    («conditional_rule.product-with-discrete-second-factor-normal» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : CompletelyNormalSpace (sp67) :=
  have _h3402 : Nonempty ℕ := condition1562
  propLogic43 _ _ _ Shared03.fact669 fact1333
    («conditional_rule.product-with-discrete-second-factor-completely-normal» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : PerfectlyNormalSpace (sp67) :=
  have _h3405 : Nonempty ℕ := condition1562
  propLogic45 _ _ _ Shared03.fact669 fact1307
    («conditional_rule.product-with-discrete-second-factor-perfectly-normal» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(PreconnectedSpace (sp67)) :=
  have _h3408 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3409 : Nonempty ℕ := condition1562
  propLogic97 _ _ _ Shared03.fact684 («conditional_rule.product-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h3412 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3413 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1315 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1567 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(LocallyConnectedSpace (sp67)) :=
  have _h3418 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3419 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1319 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(LocallyPathConnectedSpace (sp67)) :=
  have _h3422 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3423 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1325 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1570 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp67)))

private theorem fact1572 : ¬(Subsingleton TopologyByExample.CollapsedErdosInfinity) :=
  propLogic1 _ _ fact1324 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic167 _ _ _ fact1572 Shared03.fact683
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact1573 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h3434 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3435 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1335 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : TopologyByExample.TotallyPathDisconnectedSpace (sp67) :=
  propLogic5 _ _ _ fact1322 Shared02.fact277 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(TotallyDisconnectedSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic9 _ _ _ fact1304 fact1324 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h3442 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3443 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1577 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(TotallySeparatedSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic1 _ _ fact1577 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h3448 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3449 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1579 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

private theorem fact1581 : ¬(SecondCountableTopology TopologyByExample.CollapsedErdosInfinity) :=
  propLogic1 _ _ fact1309 (fun _ ↦ «conditional_rule.second-countable-implies-first-countable» (X
    := (TopologyByExample.CollapsedErdosInfinity)))

private theorem fact1582 : ¬(IndiscreteTopology TopologyByExample.CollapsedErdosInfinity) :=
  propLogic0 _ _ fact1581 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(ZeroDimensionalSpace TopologyByExample.CollapsedErdosInfinity) :=
  propLogic9 _ _ _ fact1304 fact1582 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h3458 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3459 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1583 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  have _h3462 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3463 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1343 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(DiscreteTopology (sp67)) :=
  have _h3466 : Nonempty ℕ := condition1562
  propLogic28 _ _ fact1324 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  have _h3469 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3470 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1323 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic0 _ _ fact1323 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  have _h3475 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3476 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1588 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

private theorem fact1590 : TopologyByExample.CountablyParacompactSpace (sp67) :=
  have _h3480 : Nonempty ℕ := condition1562
  propLogic43 _ _ _ Shared03.fact669 fact1308
    («conditional_rule.product-with-discrete-second-factor-countably-paracompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic3 _ _ fact1590 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(CompactSpace (sp67)) :=
  have _h3484 : Nonempty TopologyByExample.CollapsedErdosInfinity := condition1286
  have _h3485 : Nonempty ℕ := condition1562
  propLogic100 _ _ _ fact1313 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ParacompactSpace (sp67) :=
  have _h3488 : Nonempty ℕ := condition1562
  propLogic45 _ _ _ Shared03.fact669 fact1342
    («conditional_rule.product-with-discrete-second-factor-paracompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : T0Space (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1288 Shared02.fact1055
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : T1Space (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1285 Shared02.fact1038
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : T2Space (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1553 Shared02.fact1046
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : T25Space (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1556 Shared02.fact1057
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : TopologyByExample.FunctionallyHausdorffSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1287 Shared02.fact1040 fact1555 Shared02.fact1036
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : RegularSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1559 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : CompletelyRegularSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1287 Shared02.fact1040 fact1548 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CollapsedErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : NormalSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1334 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : CompletelyNormalSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1287 Shared02.fact1040 fact1333 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CollapsedErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : PerfectlyNormalSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1307 Shared02.fact1025
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : PreconnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1287 Shared02.fact1040 fact1304 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1315
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic0 _ _ fact1315 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic114 _ _ _ _ _ fact1287 Shared02.fact1040 fact1606
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(LocallyConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1319
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CollapsedErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1325
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CollapsedErdosInfinity) :=
  propLogic9 _ _ _ fact1303 fact1324 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CollapsedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1610
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem condition1612 : Nontrivial TopologyByExample.CollapsedErdosInfinity := by
  have h3527 : Nontrivial TopologyByExample.CollapsedErdosInfinity :=
    TopologyByExample.CollapsedErdosInfinity.nontrivial
  exact h3527

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h3528 : Nontrivial TopologyByExample.CollapsedErdosInfinity := condition1612
  propLogic69 _ _ _ _ _ _ fact1287 Shared02.fact1040 fact1304 Shared02.fact1029 Shared02.fact1042
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact1613 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1335
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CollapsedErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : TopologyByExample.TotallyPathDisconnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1322 Shared02.fact1037
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1577
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1579
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CollapsedErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1583
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1343 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(DiscreteTopology (sp9)) :=
  propLogic114 _ _ _ _ _ fact1287 Shared02.fact1040 fact1324 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic73 _ _ _ _ _ fact1287 Shared02.fact1040 fact1323 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic114 _ _ _ _ _ fact1287 Shared02.fact1040 fact1588
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ fact1287 Shared02.fact1040 fact1349 Shared02.fact1031
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(CompactSpace (sp9)) :=
  propLogic114 _ _ _ _ _ fact1287 Shared02.fact1040 fact1313 («conditional_rule.wedge-compact» (X
    := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ParacompactSpace (sp9) :=
  propLogic72 _ _ _ _ _ fact1287 Shared02.fact1040 fact1342 Shared02.fact1048
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CollapsedErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : T0Space (sp46) :=
  propLogic178 _ _ fact859 fact859 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : T1Space (sp46) :=
  propLogic178 _ _ fact697 fact697 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(T2Space (sp46)) :=
  propLogic179 _ _ fact862 («conditional_rule.sum-t2» (X := (TopologyByExample.CofiniteNatChain))
    (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(T25Space (sp46)) :=
  propLogic179 _ _ fact864 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic179 _ _ fact866 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(RegularSpace (sp46)) :=
  propLogic179 _ _ fact716 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic179 _ _ fact719 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(NormalSpace (sp46)) :=
  propLogic179 _ _ fact709 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic179 _ _ fact721 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic179 _ _ fact723 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(PreconnectedSpace (sp46)) :=
  have _h3577 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3578 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CofiniteNatChain))
    (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h3581 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3582 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1638 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : LocallyConnectedSpace (sp46) :=
  propLogic178 _ _ fact733 fact733 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic179 _ _ fact735 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic179 _ _ fact1372 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1637 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic8 _ _ _ fact1640 fact1638 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h3597 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  have _h3598 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : TopologyByExample.TotallyPathDisconnectedSpace (sp46) :=
  propLogic178 _ _ fact696 fact696 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact1379 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic179 _ _ fact1381 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic179 _ _ fact882 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic179 _ _ fact1384 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(DiscreteTopology (sp46)) :=
  propLogic179 _ _ fact883 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic179 _ _ fact874 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic179 _ _ fact884 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic178 _ _ fact749 fact749 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(CompactSpace (sp46)) :=
  propLogic179 _ _ fact706 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ParacompactSpace (sp46) :=
  propLogic178 _ _ fact702 fact702 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CofiniteNatChain)) (Y := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : T1Space TopologyByExample.CollapsedBernstein.Space := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : T0Space TopologyByExample.CollapsedBernstein.Space :=
  propLogic3 _ _ fact1657 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : T0Space (sp25) :=
  propLogic178 _ _ fact1658 fact1658 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : T1Space (sp25) :=
  propLogic178 _ _ fact1657 fact1657 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : PerfectlyNormalSpace TopologyByExample.CollapsedBernstein.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : CompletelyNormalSpace TopologyByExample.CollapsedBernstein.Space :=
  propLogic3 _ _ fact1661 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : NormalSpace TopologyByExample.CollapsedBernstein.Space :=
  propLogic4 _ _ fact1662 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1664 : R0Space TopologyByExample.CollapsedBernstein.Space :=
  propLogic3 _ _ fact1657 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : CompletelyRegularSpace TopologyByExample.CollapsedBernstein.Space :=
  propLogic5 _ _ _ fact1663 fact1664 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1666 : LindelofSpace TopologyByExample.CollapsedBernstein.Space :=
    TopologyByExample.CollapsedBernstein.lindelofSpace

private theorem fact1667 : TopologyByExample.RealcompactSpace
    TopologyByExample.CollapsedBernstein.Space :=
  propLogic117 _ _ _ _ fact1665 fact1658 fact1666 (fun _ _ _ ↦
    «conditional_rule.completely-regular-t0-lindelof-implies-realcompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : T2Space TopologyByExample.CollapsedBernstein.Space :=
  propLogic4 _ _ fact1667 (fun _ ↦ «conditional_rule.realcompact-implies-hausdorff» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : T2Space (sp25) :=
  propLogic178 _ _ fact1668 fact1668 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CollapsedBernstein.Space :=
  propLogic6 _ _ _ fact1665 fact1658 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : T25Space TopologyByExample.CollapsedBernstein.Space :=
  propLogic4 _ _ fact1670 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : T25Space (sp25) :=
  propLogic178 _ _ fact1671 fact1671 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : TopologyByExample.FunctionallyHausdorffSpace (sp25) :=
  propLogic178 _ _ fact1670 fact1670 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : RegularSpace TopologyByExample.CollapsedBernstein.Space :=
  propLogic4 _ _ fact1665 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : RegularSpace (sp25) :=
  propLogic178 _ _ fact1674 fact1674 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : CompletelyRegularSpace (sp25) :=
  propLogic178 _ _ fact1665 fact1665 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : NormalSpace (sp25) :=
  propLogic178 _ _ fact1663 fact1663 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : CompletelyNormalSpace (sp25) :=
  propLogic178 _ _ fact1662 fact1662 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : PerfectlyNormalSpace (sp25) :=
  propLogic178 _ _ fact1661 fact1661 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem condition1680 : Nonempty TopologyByExample.CollapsedBernstein.Space := by
  have h3663 : Nonempty TopologyByExample.CollapsedBernstein.Space := inferInstance
  exact h3663

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(PreconnectedSpace (sp25)) :=
  have _h3664 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  have _h3665 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  have _h3668 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  have _h3669 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic0 _ _ fact1682 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : LocallyConnectedSpace TopologyByExample.CollapsedBernstein.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : LocallyConnectedSpace (sp25) :=
  propLogic178 _ _ fact1684 fact1684 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CollapsedBernstein.Space := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CollapsedBernstein.Space) :=
    TopologyByExample.CollapsedBernstein.not_metrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(DiscreteTopology TopologyByExample.CollapsedBernstein.Space) :=
  propLogic0 _ _ fact1687 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(LocallyPathConnectedSpace TopologyByExample.CollapsedBernstein.Space)
    :=
  propLogic7 _ _ _ fact1686 fact1688 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic179 _ _ fact1689 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic0 _ _ fact1689 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic179 _ _ fact1691 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  propLogic0 _ _ fact1681 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic8 _ _ _ fact1685 fact1682 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  have _h3690 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  have _h3691 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic178 _ _ fact1686 fact1686 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : PreconnectedSpace TopologyByExample.CollapsedBernstein.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(TotallyDisconnectedSpace TopologyByExample.CollapsedBernstein.Space) :=
  propLogic9 _ _ _ fact1697 fact1688 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic179 _ _ fact1698 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(TotallySeparatedSpace TopologyByExample.CollapsedBernstein.Space) :=
  propLogic1 _ _ fact1698 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic179 _ _ fact1700 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(CompactSpace TopologyByExample.CollapsedBernstein.Space) :=
    TopologyByExample.CollapsedBernstein.not_compactSpace

private theorem fact1703 : ¬(IndiscreteTopology TopologyByExample.CollapsedBernstein.Space) :=
  propLogic1 _ _ fact1702 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(ZeroDimensionalSpace TopologyByExample.CollapsedBernstein.Space) :=
  propLogic9 _ _ _ fact1697 fact1703 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic179 _ _ fact1704 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic8 _ _ _ fact1657 fact1698 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic179 _ _ fact1706 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(DiscreteTopology (sp25)) :=
  propLogic179 _ _ fact1688 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic179 _ _ fact1687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic0 _ _ fact1687 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic179 _ _ fact1710 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1712 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CollapsedBernstein.Space :=
  propLogic3 _ _ fact1661 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CollapsedBernstein.Space :=
  propLogic3 _ _ fact1712 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic178 _ _ fact1713 fact1713 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(CompactSpace (sp25)) :=
  propLogic179 _ _ fact1702 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ParacompactSpace TopologyByExample.CollapsedBernstein.Space :=
  propLogic36 _ _ _ fact1666 fact1712 (fun _ _ ↦
    «conditional_rule.lindelof-countably-paracompact-implies-paracompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ParacompactSpace (sp25) :=
  propLogic178 _ _ fact1716 fact1716 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)) (Y :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : T0Space (sp21) :=
  propLogic160 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact122 Shared02.fact202
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : T1Space (sp21) :=
  propLogic160 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact110 Shared02.fact183
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(T2Space (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(T25Space (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic165 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(RegularSpace (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic165 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(NormalSpace (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic165 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : PreconnectedSpace (sp21) :=
  propLogic161 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact113 Shared02.fact189
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologyByExample.PathPreconnectedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic164 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : LocallyConnectedSpace (sp21) :=
  propLogic160 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact123 Shared02.fact199
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic8 _ _ _ fact1731 fact1734 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic8 _ _ _ fact1731 fact1729 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : TopologyByExample.TotallyPathDisconnectedSpace (sp21) :=
  propLogic160 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact93 Shared02.fact207
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic162 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(DiscreteTopology (sp21)) :=
  propLogic164 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic163 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic164 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic161 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact115 Shared02.fact191
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(CompactSpace (sp21)) :=
  propLogic164 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ParacompactSpace (sp21) :=
  propLogic160 _ _ _ _ _ Shared02.fact121 Shared02.fact195 Shared02.fact107 Shared02.fact200
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (CofiniteTopology ℕ)))

private theorem fact1748 : ¬(Subsingleton TopologyByExample.CollapsedBernstein.Space) :=
  propLogic1 _ _ fact1688 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic2 _ _ _ fact1686 fact1748 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic0 _ _ fact1749 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1751 : ¬(CountablyCompactSpace TopologyByExample.CollapsedBernstein.Space) :=
  propLogic7 _ _ _ fact1666 fact1702 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1752 : ¬(PreirreducibleSpace TopologyByExample.CollapsedBernstein.Space) :=
  propLogic27 _ _ _ fact1712 fact1751 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic53 _ _ _ _ fact1657 fact1684 fact1752 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic8 _ _ _ fact1684 fact1689 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1755 : TopologyByExample.HasClosedPoint
    TopologyByExample.CollapsedBernstein.Space :=
  have _h3810 : Nonempty TopologyByExample.CollapsedBernstein.Space := condition1680
  propLogic3 _ _ fact1657 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1756 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic10 _ _ _ fact1755 fact1702 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CollapsedBernstein.Space) :=
  propLogic11 _ _ _ fact1663 fact1756 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.CollapsedBernstein.Space)))

private theorem fact1758 : ¬(PreirreducibleSpace TopologyByExample.CofiniteNatChain) :=
  propLogic27 _ _ _ fact718 fact707 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic53 _ _ _ _ fact697 fact733 fact1758 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact1759 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : TopologyByExample.HasDispersionPoint
    TopologyByExample.CompleteErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1761 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1763 : ¬(SigmaCompactSpace TopologyByExample.CompleteErdosInfinity) :=
    TopologyByExample.CompleteErdosInfinity.not_sigmaCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(CompactSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic0 _ _ fact1763 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1765 : ¬(Finite TopologyByExample.CompleteErdosInfinity) :=
  propLogic1 _ _ fact1764 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : T0Space TopologyByExample.CompleteErdosInfinity :=
  propLogic189 _ _ _ fact1762 fact1765 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : T0Space (sp26) :=
  propLogic5 _ _ _ fact1766 Shared02.fact1055 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X
    := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompleteErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : TopologicalSpace.MetrizableSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1768 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : T2Space TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1769 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : T1Space TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1770 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : T1Space (sp26) :=
  propLogic5 _ _ _ fact1771 Shared02.fact1038 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X
    := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : T2Space (sp26) :=
  propLogic5 _ _ _ fact1770 Shared02.fact1046 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X
    := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact1774 : TopologyByExample.SubmetrizableSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1769 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1774 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : T25Space TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1775 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : T25Space (sp26) :=
  propLogic5 _ _ _ fact1776 Shared02.fact1057 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : TopologyByExample.FunctionallyHausdorffSpace (sp26) :=
  propLogic5 _ _ _ fact1775 Shared02.fact1036 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : RegularSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1769 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : RegularSpace (sp26) :=
  propLogic5 _ _ _ fact1779 Shared02.fact1027 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ParacompactSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1769 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : NormalSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic5 _ _ _ fact1781 fact1770 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1783 : R0Space TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1779 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : CompletelyRegularSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic5 _ _ _ fact1782 fact1783 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : CompletelyRegularSpace (sp26) :=
  propLogic5 _ _ _ fact1784 Shared02.fact1028 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : PerfectlyNormalSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1769 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1787 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1786 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : NormalSpace (sp26) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact1782 fact1787 Shared02.fact1021 Shared02.fact1027
    Shared02.fact1053 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : TopologicalSpace.MetrizableSpace (sp26) :=
  propLogic5 _ _ _ fact1769 Shared02.fact1022 (fun _ _ ↦
    «conditional_rule.product-metrizable.forward» (X := (TopologyByExample.CompleteErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : PerfectlyNormalSpace (sp26) :=
  propLogic4 _ _ fact1789 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : CompletelyNormalSpace (sp26) :=
  propLogic3 _ _ fact1790 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : PreconnectedSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic4 _ _ fact1762 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : PreconnectedSpace (sp26) :=
  propLogic5 _ _ _ fact1792 Shared02.fact1029 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.CompleteErdosInfinity))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact1794 : ¬(IndiscreteTopology TopologyByExample.CompleteErdosInfinity) :=
  propLogic1 _ _ fact1764 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1795 : ¬(PreirreducibleSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic38 _ _ _ fact1779 fact1794 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

private theorem fact1796 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic10 _ _ _ fact1761 fact1764 (fun _ _ ↦
    «conditional_rule.ultraconnected-dispersion-implies-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic51 _ _ _ _ fact1761 fact1795 fact1796 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (h3 := h3))

private theorem condition1798 : Nonempty TopologyByExample.CompleteErdosInfinity := by
  have h3889 : Nonempty TopologyByExample.CompleteErdosInfinity := inferInstance
  exact h3889

private theorem condition1799 : Nonempty TopologyByExample.PseudoArcConstruction.Space := by
  have h3891 : Nonempty TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h3891

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  have _h3890 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3892 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1797 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic0 _ _ fact1800 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(LocallyConnectedSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic143 _ _ _ _ fact1771 fact1762 fact1795 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(LocallyConnectedSpace (sp26)) :=
  have _h3899 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3900 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1802 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact1804 : SecondCountableTopology TopologyByExample.CompleteErdosInfinity :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic12 _ _ _ fact1804 fact1763 (fun _ _ ↦
    «conditional_rule.scattered-second-countable-implies-sigma-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(DiscreteTopology TopologyByExample.CompleteErdosInfinity) :=
  propLogic0 _ _ fact1805 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic9 _ _ _ fact1762 fact1806 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(LocallyPathConnectedSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic7 _ _ _ fact1770 fact1807 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(LocallyPathConnectedSpace (sp26)) :=
  have _h3911 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3912 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1808 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic0 _ _ fact1809 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp26)))

private theorem fact1811 : ¬(Subsingleton TopologyByExample.CompleteErdosInfinity) :=
  propLogic1 _ _ fact1806 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic167 _ _ _ fact1811 Shared02.fact1049
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact1812 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic11 _ _ _ fact1782 fact1796 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  have _h3925 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3926 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1814 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic41 _ _ _ fact1762 fact1770 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : TopologyByExample.TotallyPathDisconnectedSpace (sp26) :=
  propLogic5 _ _ _ fact1816 Shared02.fact1037 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TotallyDisconnectedSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic9 _ _ _ fact1792 fact1806 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TotallyDisconnectedSpace (sp26)) :=
  have _h3935 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3936 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1818 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(TotallySeparatedSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic1 _ _ fact1818 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(TotallySeparatedSpace (sp26)) :=
  have _h3941 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3942 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1820 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(ZeroDimensionalSpace TopologyByExample.CompleteErdosInfinity) :=
  propLogic9 _ _ _ fact1792 fact1794 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(ZeroDimensionalSpace (sp26)) :=
  have _h3947 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3948 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1822 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  have _h3951 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3952 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1805 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(DiscreteTopology (sp26)) :=
  have _h3955 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic28 _ _ fact1806 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : TopologicalSpace.IsCompletelyMetrizableSpace (sp26) :=
  propLogic5 _ _ _ fact1768 Shared02.fact1024 (fun _ _ ↦
    «conditional_rule.product-completely-metrizable.forward» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1787 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic172 _ _ _ _ _ fact1827 Shared02.fact1021
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(CompactSpace (sp26)) :=
  have _h3964 : Nonempty TopologyByExample.CompleteErdosInfinity := condition1798
  have _h3965 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition1799
  propLogic100 _ _ _ fact1764 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ParacompactSpace (sp26) :=
  propLogic126 _ _ _ fact1781 Shared02.fact1021 («conditional_rule.product-paracompact-compact» (X
    := (TopologyByExample.CompleteErdosInfinity)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : CompletelyNormalSpace TopologyByExample.CompleteErdosInfinity :=
  propLogic3 _ _ fact1786 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompleteErdosInfinity) :=
  propLogic12 _ _ _ fact1762 fact1811 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompleteErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.CompleteErdos) :=
  propLogic0 _ _ Shared02.fact233 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected»
    (X := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.CompleteErdos) :=
  propLogic0 _ _ Shared02.fact225 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.CompleteErdos)
    :=
  propLogic1 _ _ fact1834 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : T0Space (sp33) :=
  propLogic5 _ _ _ Shared02.fact202 Shared01.fact1057 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

private theorem condition1837 : Nonempty (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) := by
  have h3983 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    inferInstance
  exact h3983

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(T1Space (sp33)) :=
  have _h3982 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h3984 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic97 _ _ _ Shared01.fact1064 («conditional_rule.product-t1» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(T2Space (sp33)) :=
  have _h3987 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h3988 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(T25Space (sp33)) :=
  have _h3991 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h3992 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  have _h3995 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h3996 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(RegularSpace (sp33)) :=
  have _h3999 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4000 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(CompletelyRegularSpace (sp33)) :=
  have _h4003 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4004 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(NormalSpace (sp33)) :=
  have _h4007 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(CompletelyNormalSpace (sp33)) :=
  have _h4010 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(PerfectlyNormalSpace (sp33)) :=
  have _h4013 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic28 _ _ Shared02.fact201 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : PreconnectedSpace (sp33) :=
  propLogic5 _ _ _ Shared02.fact189 Shared01.fact1045 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h4018 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4019 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact1848 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(LocallyConnectedSpace (sp33)) :=
  have _h4024 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4025 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic97 _ _ _ Shared01.fact1051 («conditional_rule.product-locally-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(LocallyPathConnectedSpace (sp33)) :=
  have _h4028 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4029 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact1851 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic167 _ _ _ Shared02.fact204 Shared01.fact1055
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact1853 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h4038 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4039 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic97 _ _ _ Shared01.fact1054 («conditional_rule.product-strongly-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  have _h4042 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4043 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic97 _ _ _ Shared01.fact1065 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(TotallyDisconnectedSpace (sp33)) :=
  have _h4046 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4047 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(TotallySeparatedSpace (sp33)) :=
  have _h4050 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4051 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(ZeroDimensionalSpace (sp33)) :=
  have _h4054 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4055 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  have _h4058 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4059 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(DiscreteTopology (sp33)) :=
  have _h4062 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic28 _ _ Shared02.fact192 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  have _h4065 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4066 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  have _h4069 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4070 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)) :=
    condition1837
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic99 _ _ _ _ _ Shared02.fact172 Shared01.fact1049
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : CompactSpace (sp33) :=
  propLogic5 _ _ _ Shared02.fact172 Shared01.fact1043 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ParacompactSpace (sp33) :=
  propLogic101 _ _ _ Shared02.fact172 Shared01.fact1053
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : T0Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact202 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : T1Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact183 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(T2Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(T25Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(RegularSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(NormalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : PreconnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact189 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic12 _ _ _ fact1868 fact1883 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic12 _ _ _ fact1868 fact1883 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(DiscreteTopology (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact191 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : CompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact172 Shared03.fact378
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ParacompactSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact373 Shared02.fact200 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(T0Space (sp59)) :=
  propLogic47 _ _ Shared02.fact195 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(T0Space (sp38)) :=
  propLogic97 _ _ _ fact1897 («conditional_rule.sum-t0» (X := (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(T1Space (sp59)) :=
  propLogic1 _ _ fact1897 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(T1Space (sp38)) :=
  propLogic97 _ _ _ fact1899 («conditional_rule.sum-t1» (X := (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(T2Space (sp38)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(T25Space (sp38)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(RegularSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(NormalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

private theorem condition1909 : Nonempty (sp59) := by
  have h4164 : Nonempty (sp59) := inferInstance
  exact h4164

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(PreconnectedSpace (sp38)) :=
  have _h4163 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4165 : Nonempty (sp59) := condition1909
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h4168 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4169 : Nonempty (sp59) := condition1909
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact1911 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : LocallyConnectedSpace (sp59) :=
  propLogic81 _ _ _ Shared02.fact195 Shared02.fact199
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : LocallyConnectedSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact199 fact1913 («conditional_rule.sum-locally-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact1910 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic8 _ _ _ fact1914 fact1911 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h4186 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4187 : Nonempty (sp59) := condition1909
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic47 _ _ Shared02.fact195
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic97 _ _ _ fact1920 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(DiscreteTopology (sp38)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic61 _ _ _ Shared02.fact195 Shared02.fact191
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact191 fact1929 («conditional_rule.sum-countably-metacompact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : CompactSpace (sp59) :=
  propLogic61 _ _ _ Shared02.fact195 Shared02.fact172
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : CompactSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact172 fact1931 («conditional_rule.sum-compact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ParacompactSpace (sp59) :=
  propLogic81 _ _ _ Shared02.fact195 Shared02.fact200
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ParacompactSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact200 fact1933 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : T0Space (sp65) :=
  propLogic105 _ _ Shared02.fact202 («conditional_rule.uniform-cone-t0» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : T0Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact202 fact1935 («conditional_rule.sum-t0» (X := (CofiniteTopology
    ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : T1Space (sp65) :=
  propLogic105 _ _ Shared02.fact183 («conditional_rule.uniform-cone-t1» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : T1Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact183 fact1937 («conditional_rule.sum-t1» (X := (CofiniteTopology
    ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(T2Space (sp45)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(T25Space (sp45)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(RegularSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(NormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

private theorem condition1947 : Nonempty (sp65) := by
  have h4245 : Nonempty (sp65) := inferInstance
  exact h4245

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(PreconnectedSpace (sp45)) :=
  have _h4244 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4246 : Nonempty (sp65) := condition1947
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h4249 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4250 : Nonempty (sp65) := condition1947
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact1949 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : LocallyConnectedSpace (sp65) :=
  propLogic4 _ _ Shared02.fact199 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : LocallyConnectedSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact199 fact1951 («conditional_rule.sum-locally-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact1948 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : TopologyByExample.PathPreconnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  have _h4271 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (CofiniteTopology ℕ)))

private theorem fact1958 : ¬(Subsingleton (sp65)) :=
  propLogic1 _ _ fact1957 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic48 _ _ _ fact1956 fact1958 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic97 _ _ _ fact1959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact1938 fact1960 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h4278 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h4279 : Nonempty (sp65) := condition1947
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(DiscreteTopology (sp45)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic105 _ _ Shared02.fact191 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact191 fact1970 («conditional_rule.sum-countably-metacompact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : CompactSpace (sp65) :=
  have _h4301 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic4 _ _ Shared02.fact172 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : CompactSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact172 fact1972 («conditional_rule.sum-compact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ParacompactSpace (sp65) :=
  propLogic14 _ _ Shared02.fact200 («conditional_rule.uniform-cone-paracompact» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ParacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact200 fact1974 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℕ)) (Y := (sp65)))

private theorem fact1976 : WeaklyLocallyCompactSpace (CofiniteTopology ℕ) :=
  propLogic4 _ _ Shared02.fact172 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X := (CofiniteTopology ℕ)))

private theorem fact1977 : WeaklyLocallyCompactSpace (sp59) :=
  propLogic81 _ _ _ Shared02.fact195 fact1976
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(RegularSpace (sp59)) :=
  propLogic84 _ _ _ Shared02.fact195 Shared02.fact203
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(T2Space (sp59)) :=
  propLogic39 _ _ _ fact1977 fact1978 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(T25Space (sp59)) :=
  propLogic1 _ _ fact1979 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic0 _ _ fact1980 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic120 _ _ _ Shared02.fact195 Shared02.fact188
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(NormalSpace (sp59)) :=
  propLogic84 _ _ _ Shared02.fact195 Shared02.fact179
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic120 _ _ _ Shared02.fact195 Shared02.fact180
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic84 _ _ _ Shared02.fact195 Shared02.fact201
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : PreconnectedSpace (sp59) :=
  propLogic61 _ _ _ Shared02.fact195 Shared02.fact189
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  propLogic84 _ _ _ Shared02.fact195 Shared02.fact169
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic120 _ _ _ Shared02.fact195 Shared02.fact170
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic84 _ _ _ Shared02.fact195 Shared02.fact197
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic47 _ _ Shared02.fact195
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (CofiniteTopology
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic24 _ _ Shared02.fact195 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1991 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  propLogic47 _ _ Shared02.fact195
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1920 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic1 _ _ fact1979 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic47 _ _ Shared02.fact195 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic0 _ _ fact1897 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(DiscreteTopology (sp59)) :=
  propLogic0 _ _ fact1996 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic0 _ _ fact1978 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic8 _ _ _ fact1913 fact1989 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp59)))

private theorem fact2001 : TopologyByExample.HasClosedPoint (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : T0Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact202 fact1935
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : T1Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact183 fact1937
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(T2Space (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact173 («conditional_rule.wedge-t2» (X
    := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(T25Space (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(RegularSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(NormalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : PreconnectedSpace (sp65) :=
  propLogic3 _ _ fact1956 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : PreconnectedSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact189 fact2012
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : LocallyConnectedSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact199 fact1951
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 fact2001 fact1959
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic12 _ _ _ fact2003 fact2019 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic12 _ _ _ fact2003 fact2019 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h4402 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 fact2001 fact2022
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(DiscreteTopology (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact191 fact1970
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : CompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact172 fact1972
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ParacompactSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 fact2001 Shared02.fact200 fact1974
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(T0Space (sp28)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(T1Space (sp28)) :=
  propLogic1 _ _ fact2034 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp28)))

private theorem fact2036 : WeaklyLocallyCompactSpace (sp65) :=
  propLogic105 _ _ Shared02.fact172 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (CofiniteTopology ℕ)))

private theorem fact2037 : WeaklyLocallyCompactSpace (sp28) :=
  propLogic45 _ _ _ fact2001 fact2036
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(RegularSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact203 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(RegularSpace (sp28)) :=
  propLogic46 _ _ _ fact2001 fact2038 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(T2Space (sp28)) :=
  propLogic39 _ _ _ fact2037 fact2039 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(T25Space (sp28)) :=
  propLogic1 _ _ fact2040 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic0 _ _ fact2041 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic107 _ _ Shared02.fact188 («conditional_rule.uniform-cone-completely-regular» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic44 _ _ _ fact2001 fact2043 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(NormalSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact179 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ¬(NormalSpace (sp28)) :=
  propLogic46 _ _ _ fact2001 fact2045 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact180 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic44 _ _ _ fact2001 fact2047 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic13 _ _ Shared02.fact201 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic46 _ _ _ fact2001 fact2049 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : PreconnectedSpace (sp28) :=
  propLogic43 _ _ _ fact2001 fact2012 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic45 _ _ _ fact2001 fact1956 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic24 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : LocallyConnectedSpace (sp28) :=
  propLogic45 _ _ _ fact2001 fact1951 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact197
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic46 _ _ _ fact2001 fact2055
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic24 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact2058 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic0 _ _ fact2061 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic1 _ _ fact2040 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic0 _ _ fact2034 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(DiscreteTopology (sp28)) :=
  propLogic0 _ _ fact2064 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic0 _ _ fact2039 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic8 _ _ _ fact2054 fact2056 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic43 _ _ _ fact2001 fact1970
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : CompactSpace (sp28) :=
  propLogic43 _ _ _ fact2001 fact1972 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ParacompactSpace (sp28) :=
  propLogic45 _ _ _ fact2001 fact1974 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(T0Space (sp27)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(T1Space (sp27)) :=
  propLogic1 _ _ fact2072 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp27)))

private theorem fact2074 : WeaklyLocallyCompactSpace (sp27) :=
  propLogic45 _ _ _ fact2001 fact2036
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(RegularSpace (sp27)) :=
  propLogic46 _ _ _ fact2001 fact2038 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(T2Space (sp27)) :=
  propLogic39 _ _ _ fact2074 fact2075 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(T25Space (sp27)) :=
  propLogic1 _ _ fact2076 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic0 _ _ fact2077 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic44 _ _ _ fact2001 fact2043 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(NormalSpace (sp27)) :=
  propLogic46 _ _ _ fact2001 fact2045 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic44 _ _ _ fact2001 fact2047 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic46 _ _ _ fact2001 fact2049 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : PreconnectedSpace (sp27) :=
  propLogic43 _ _ _ fact2001 fact2012 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic45 _ _ _ fact2001 fact1956 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : TopologyByExample.ArcConnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : TopologyByExample.ArcConnectedSpace (sp27) :=
  propLogic43 _ _ _ fact2001 fact2085 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : LocallyConnectedSpace (sp27) :=
  propLogic45 _ _ _ fact2001 fact1951 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic46 _ _ _ fact2001 fact2055
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic24 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact2090 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic0 _ _ fact2093 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic1 _ _ fact2076 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic47 _ _ fact2001 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic0 _ _ fact2072 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(DiscreteTopology (sp27)) :=
  propLogic0 _ _ fact2096 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic0 _ _ fact2075 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic8 _ _ _ fact2087 fact2088 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic43 _ _ _ fact2001 fact1970
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : CompactSpace (sp27) :=
  propLogic43 _ _ _ fact2001 fact1972 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ParacompactSpace (sp27) :=
  propLogic45 _ _ _ fact2001 fact1974 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(T2Space (sp65)) :=
  propLogic32 _ _ Shared02.fact173 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(T25Space (sp65)) :=
  propLogic107 _ _ Shared02.fact193 («conditional_rule.uniform-cone-urysohn» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic107 _ _ Shared02.fact194 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact2055 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1957 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact174 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(DiscreteTopology (sp65)) :=
  propLogic0 _ _ fact2109 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic9 _ _ _ fact2012 fact2110 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic1 _ _ fact2104 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h4584 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  have _h4587 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact175
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(T0Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(T1Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(T2Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(T25Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : RegularSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact704 fact906 («conditional_rule.sum-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : CompletelyRegularSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact681 fact910 («conditional_rule.sum-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : NormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact696 fact914 («conditional_rule.sum-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : CompletelyNormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact676 fact913 («conditional_rule.sum-completely-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic93 _ _ _ fact919 («conditional_rule.sum-perfectly-normal» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(PreconnectedSpace (sp54)) :=
  have _h4612 : Nonempty (WithTopology Bool ⊤) := condition451
  have _h4613 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h4616 : Nonempty (WithTopology Bool ⊤) := condition451
  have _h4617 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact2127 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : LocallyConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact631 fact926 («conditional_rule.sum-locally-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : LocallyPathConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact630 fact895 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact2126 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic8 _ _ _ fact2129 fact2127 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h4632 : Nonempty (WithTopology Bool ⊤) := condition451
  have _h4633 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic93 _ _ _ fact1120 («conditional_rule.sum-totally-path-disconnected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic93 _ _ _ fact1122 («conditional_rule.sum-totally-disconnected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic93 _ _ _ fact1124 («conditional_rule.sum-totally-separated» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic93 _ _ _ fact1126 («conditional_rule.sum-zero-dimensional» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic93 _ _ _ fact1128 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(DiscreteTopology (sp54)) :=
  propLogic93 _ _ _ fact1119 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic93 _ _ _ fact1118 («conditional_rule.sum-metrizable» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic93 _ _ _ fact1132 («conditional_rule.sum-completely-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1180 fact952 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : CompactSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact689 fact904 («conditional_rule.sum-compact» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ParacompactSpace (sp54) :=
  propLogic137 _ _ _ Shared01.fact428 fact956 («conditional_rule.sum-paracompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(T0Space (sp41)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(T1Space (sp41)) :=
  propLogic1 _ _ fact2146 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : TopologyByExample.PathPreconnectedSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact963 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic24 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(T2Space (sp41)) :=
  propLogic10 _ _ _ fact2148 fact2149 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(T25Space (sp41)) :=
  propLogic1 _ _ fact2150 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic0 _ _ fact2151 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : RegularSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact906 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : CompletelyRegularSpace (sp41) :=
  propLogic61 _ _ _ fact889 fact910 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : NormalSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact914 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : CompletelyNormalSpace (sp41) :=
  propLogic61 _ _ _ fact889 fact913 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic84 _ _ _ fact889 fact919 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : PreconnectedSpace (sp41) :=
  propLogic61 _ _ _ fact889 fact980 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : LocallyConnectedSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact926 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : LocallyPathConnectedSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact895
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic24 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact2162 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic0 _ _ fact2165 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic1 _ _ fact2150 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic0 _ _ fact2146 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(DiscreteTopology (sp41)) :=
  propLogic0 _ _ fact2168 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic0 _ _ fact2157 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic0 _ _ fact2171 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic61 _ _ _ fact889 fact952
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : CompactSpace (sp41) :=
  propLogic61 _ _ _ fact889 fact904 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ParacompactSpace (sp41) :=
  propLogic81 _ _ _ fact889 fact956 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : PreconnectedSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact980 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact963 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : TopologyByExample.ArcConnectedSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact962 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact2179 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : CompactSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact904 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(T0Space (sp74)) :=
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(T1Space (sp74)) :=
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.sum-t1» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(T2Space (sp74)) :=
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.sum-t2» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(T25Space (sp74)) :=
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℝ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(RegularSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.sum-regular» (X := (CofiniteTopology ℝ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(CompletelyRegularSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(NormalSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact101 («conditional_rule.sum-normal» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(CompletelyNormalSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact102 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact121 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(PreconnectedSpace (sp74)) :=
  have _h4752 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4753 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  have _h4756 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4757 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact2194 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : LocallyConnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact117 Shared02.fact1143 («conditional_rule.sum-locally-connected»
    (X := (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : LocallyPathConnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact118 Shared02.fact874
    («conditional_rule.sum-locally-path-connected» (X := (CofiniteTopology ℝ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : TopologyByExample.LocallyArcConnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact116 Shared02.fact873
    («conditional_rule.sum-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic0 _ _ fact2193 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic8 _ _ _ fact2196 fact2194 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h4772 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4773 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TotallyDisconnectedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(TotallySeparatedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(ZeroDimensionalSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℝ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(DiscreteTopology (sp74)) :=
  propLogic100 _ _ _ Shared01.fact111 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℝ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.sum-metrizable» (X := (CofiniteTopology ℝ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact110 Shared00.fact442
    («conditional_rule.sum-countably-metacompact» (X := (CofiniteTopology ℝ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : CompactSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact89 Shared00.fact428 («conditional_rule.sum-compact» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ParacompactSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact119 Shared00.fact451 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : T0Space (sp73) :=
  propLogic178 _ _ Shared01.fact103 Shared01.fact103 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : T1Space (sp73) :=
  propLogic178 _ _ Shared01.fact95 Shared01.fact95 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(T2Space (sp73)) :=
  propLogic179 _ _ Shared01.fact90 («conditional_rule.sum-t2» (X := (CofiniteTopology ℝ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(T25Space (sp73)) :=
  propLogic179 _ _ Shared01.fact104 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℝ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact112 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(RegularSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact105 («conditional_rule.sum-regular» (X := (CofiniteTopology ℝ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact106 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(NormalSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact101 («conditional_rule.sum-normal» (X := (CofiniteTopology ℝ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact102 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact121 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(PreconnectedSpace (sp73)) :=
  have _h4818 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4819 : Nonempty (CofiniteTopology ℝ) := condition483
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h4822 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4823 : Nonempty (CofiniteTopology ℝ) := condition483
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2224 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : LocallyConnectedSpace (sp73) :=
  propLogic178 _ _ Shared01.fact117 Shared01.fact117 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : LocallyPathConnectedSpace (sp73) :=
  propLogic178 _ _ Shared01.fact118 Shared01.fact118 («conditional_rule.sum-locally-path-connected»
    (X := (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : TopologyByExample.LocallyArcConnectedSpace (sp73) :=
  propLogic178 _ _ Shared01.fact116 Shared01.fact116 («conditional_rule.sum-locally-arc-connected»
    (X := (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02
