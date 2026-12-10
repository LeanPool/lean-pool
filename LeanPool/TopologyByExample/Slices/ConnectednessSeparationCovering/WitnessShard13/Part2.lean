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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TopologyByExample.CountablyMetacompactSpace (sp69)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(CompactSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(ParacompactSpace (sp69)) :=
  propLogic68 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(T0Space (sp46)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(T1Space (sp46)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(T2Space (sp46)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(T25Space (sp46)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : RegularSpace (sp46) :=
  propLogic137 _ _ _ Shared03.fact821 Shared00.fact983 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : CompletelyRegularSpace (sp46) :=
  propLogic137 _ _ _ Shared01.fact180 Shared00.fact970 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(NormalSpace (sp46)) :=
  propLogic93 _ _ _ fact409 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic93 _ _ _ fact412 («conditional_rule.sum-completely-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic93 _ _ _ fact415 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1082 : Nonempty ℝ := by
  have h2239 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h2239

private theorem condition1083 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h2240 : Nonempty ℝ := condition1082
  let : Nonempty ℝ := h2240
  have h2241 : Nonempty (WithTopology Bool ⊤) := condition689
  let : Nonempty (WithTopology Bool ⊤) := h2241
  have h2238 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h2238

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(PreconnectedSpace (sp46)) :=
  have _h2242 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2243 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h2246 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2247 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1085 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : LocallyConnectedSpace (sp46) :=
  propLogic137 _ _ _ Shared01.fact209 Shared00.fact982 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : LocallyPathConnectedSpace (sp46) :=
  propLogic137 _ _ _ Shared01.fact210 Shared00.fact980
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : TopologyByExample.LocallyArcConnectedSpace (sp46) :=
  propLogic137 _ _ _ Shared01.fact205 Shared00.fact981
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1084 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

private theorem fact1091 : ¬(TopologyByExample.HasCountableDispersionSet (sp46)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1091 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h2264 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2265 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(DiscreteTopology (sp46)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(TopologyByExample.CountablyMetacompactSpace (sp46)) :=
  propLogic93 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(CompactSpace (sp46)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(ParacompactSpace (sp46)) :=
  propLogic93 _ _ _ fact452 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : T0Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared00.fact976 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : T1Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared00.fact975 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : T2Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared00.fact967 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : T25Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared00.fact985 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1103 Shared00.fact977
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : RegularSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared00.fact983 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : CompletelyRegularSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1092 Shared00.fact970 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(NormalSpace (sp62)) :=
  propLogic93 _ _ _ fact409 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic93 _ _ _ fact412 («conditional_rule.sum-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic93 _ _ _ fact415 («conditional_rule.sum-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

private theorem condition1115 : Nonempty unitInterval := by
  have h2310 : Nonempty unitInterval := inferInstance
  exact h2310

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(PreconnectedSpace (sp62)) :=
  have _h2311 : Nonempty unitInterval := condition1115
  have _h2312 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h2315 : Nonempty unitInterval := condition1115
  have _h2316 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact1117 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : LocallyConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1109 Shared00.fact982 («conditional_rule.sum-locally-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : LocallyPathConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1110 Shared00.fact980
    («conditional_rule.sum-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : TopologyByExample.LocallyArcConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1081 Shared00.fact981
    («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact1116 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ fact54 («conditional_rule.sum-totally-path-disconnected» (X := (unitInterval))
    (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact1106 fact1123 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h2333 : Nonempty unitInterval := condition1115
  have _h2334 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ fact58 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic93 _ _ _ fact60 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic93 _ _ _ fact702 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic93 _ _ _ fact65 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(DiscreteTopology (sp62)) :=
  propLogic93 _ _ _ Shared00.fact974 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

private theorem fact1131 : ¬(FirstCountableTopology TopologyByExample.RealsContinuumPower) :=
    TopologyByExample.RealsContinuumPower.not_firstCountableTopology

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RealsContinuumPower) :=
  propLogic1 _ _ fact1131 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic93 _ _ _ fact1132 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RealsContinuumPower) :=
  propLogic0 _ _ fact1132 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic93 _ _ _ fact1134 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(TopologyByExample.CountablyMetacompactSpace (sp62)) :=
  propLogic93 _ _ _ Shared00.fact972 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(CompactSpace (sp62)) :=
  propLogic93 _ _ _ fact449 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(ParacompactSpace (sp62)) :=
  propLogic93 _ _ _ fact452 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : T0Space (sp57) :=
  propLogic137 _ _ _ Shared01.fact657 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(T1Space (sp57)) :=
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(T2Space (sp57)) :=
  propLogic93 _ _ _ fact75 («conditional_rule.sum-t2» (X := (TopologyByExample.ContinuumCube)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(T25Space (sp57)) :=
  propLogic93 _ _ _ fact77 («conditional_rule.sum-urysohn» (X := (TopologyByExample.ContinuumCube))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  propLogic93 _ _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(RegularSpace (sp57)) :=
  propLogic93 _ _ _ fact83 («conditional_rule.sum-regular» (X := (TopologyByExample.ContinuumCube))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(CompletelyRegularSpace (sp57)) :=
  propLogic93 _ _ _ fact85 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : NormalSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact260 Shared01.fact953 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(CompletelyNormalSpace (sp57)) :=
  propLogic68 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

private theorem condition1149 : Nonempty TopologyByExample.ContinuumCube := by
  have h2381 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h2381

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(PreconnectedSpace (sp57)) :=
  have _h2382 : Nonempty TopologyByExample.ContinuumCube := condition1149
  have _h2383 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h2386 : Nonempty TopologyByExample.ContinuumCube := condition1149
  have _h2387 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact1151 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : LocallyConnectedSpace (sp57) :=
  propLogic137 _ _ _ Shared02.fact392 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : LocallyPathConnectedSpace (sp57) :=
  propLogic137 _ _ _ Shared02.fact391 Shared01.fact951
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : TopologyByExample.LocallyArcConnectedSpace (sp57) :=
  propLogic137 _ _ _ Shared02.fact390 Shared01.fact950
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact1150 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic8 _ _ _ fact1153 fact1151 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h2402 : Nonempty TopologyByExample.ContinuumCube := condition1149
  have _h2403 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(DiscreteTopology (sp57)) :=
  propLogic68 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologyByExample.CountablyMetacompactSpace (sp57)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(CompactSpace (sp57)) :=
  propLogic93 _ _ _ Shared01.fact938 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(ParacompactSpace (sp57)) :=
  propLogic93 _ _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(T0Space (sp53)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(T1Space (sp53)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(T2Space (sp53)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(T25Space (sp53)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : RegularSpace (sp53) :=
  propLogic137 _ _ _ Shared03.fact821 Shared01.fact409 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : CompletelyRegularSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact180 Shared01.fact389 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : NormalSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact220 Shared01.fact387 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic93 _ _ _ Shared01.fact381 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic93 _ _ _ Shared01.fact382 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(PreconnectedSpace (sp53)) :=
  have _h2448 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2449 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h2452 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2453 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact1181 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : LocallyConnectedSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact209 Shared01.fact402 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : LocallyPathConnectedSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact210 Shared01.fact371
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : TopologyByExample.LocallyArcConnectedSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact205 Shared01.fact994
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact1180 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

private theorem fact1187 : ¬(TopologyByExample.HasCountableDispersionSet (sp53)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1187 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h2470 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2471 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(DiscreteTopology (sp53)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic93 _ _ _ Shared01.fact376 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(CompactSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(ParacompactSpace (sp53)) :=
  propLogic93 _ _ _ Shared01.fact406 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(T0Space (sp72)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(T1Space (sp72)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(T2Space (sp72)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(T25Space (sp72)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(RegularSpace (sp72)) :=
  propLogic93 _ _ _ fact83 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(CompletelyRegularSpace (sp72)) :=
  propLogic93 _ _ _ fact85 («conditional_rule.sum-completely-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : NormalSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact220 Shared01.fact953 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : CompletelyNormalSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact179 Shared01.fact941 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic93 _ _ _ fact106 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(PreconnectedSpace (sp72)) :=
  have _h2516 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2517 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h2520 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2521 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact1212 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : LocallyConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact209 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : LocallyPathConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact210 Shared01.fact951
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : TopologyByExample.LocallyArcConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared01.fact205 Shared01.fact950
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact1211 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

private theorem fact1218 : ¬(TopologyByExample.HasCountableDispersionSet (sp72)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact1218 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h2538 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1083
  have _h2539 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(DiscreteTopology (sp72)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.CountablyMetacompactSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(CompactSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(ParacompactSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : T0Space (sp74) :=
  propLogic178 _ _ Shared01.fact957 Shared01.fact957 («conditional_rule.sum-t0» (X :=
    (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(T1Space (sp74)) :=
  propLogic179 _ _ Shared01.fact958 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(T2Space (sp74)) :=
  propLogic179 _ _ fact75 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(T25Space (sp74)) :=
  propLogic179 _ _ fact77 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  propLogic179 _ _ fact79 («conditional_rule.sum-functionally-hausdorff» (X := (Topology.WithUpper
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(RegularSpace (sp74)) :=
  propLogic179 _ _ fact83 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(CompletelyRegularSpace (sp74)) :=
  propLogic179 _ _ fact85 («conditional_rule.sum-completely-regular» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : NormalSpace (sp74) :=
  propLogic178 _ _ Shared01.fact953 Shared01.fact953 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : CompletelyNormalSpace (sp74) :=
  propLogic178 _ _ Shared01.fact941 Shared01.fact941 («conditional_rule.sum-completely-normal» (X
    := (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic179 _ _ fact106 («conditional_rule.sum-perfectly-normal» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(PreconnectedSpace (sp74)) :=
  have _h2584 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h2585 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  have _h2588 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h2589 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact1243 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : LocallyConnectedSpace (sp74) :=
  propLogic178 _ _ Shared01.fact952 Shared01.fact952 («conditional_rule.sum-locally-connected» (X
    := (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : LocallyPathConnectedSpace (sp74) :=
  propLogic178 _ _ Shared01.fact951 Shared01.fact951 («conditional_rule.sum-locally-path-connected»
    (X := (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : TopologyByExample.LocallyArcConnectedSpace (sp74) :=
  propLogic178 _ _ Shared01.fact950 Shared01.fact950 («conditional_rule.sum-locally-arc-connected»
    (X := (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic0 _ _ fact1242 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic8 _ _ _ fact1245 fact1243 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h2604 : Nonempty (Topology.WithUpper ℝ) := condition91
  have _h2605 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic179 _ _ Shared01.fact959 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TotallyDisconnectedSpace (sp74)) :=
  propLogic179 _ _ fact102 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TotallySeparatedSpace (sp74)) :=
  propLogic179 _ _ fact104 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(ZeroDimensionalSpace (sp74)) :=
  propLogic179 _ _ fact107 («conditional_rule.sum-zero-dimensional» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic179 _ _ fact110 («conditional_rule.sum-scattered» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(DiscreteTopology (sp74)) :=
  propLogic179 _ _ Shared01.fact946 («conditional_rule.sum-discrete» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic179 _ _ fact799 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic179 _ _ fact803 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologyByExample.CountablyMetacompactSpace (sp74)) :=
  propLogic179 _ _ Shared01.fact944 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(CompactSpace (sp74)) :=
  propLogic179 _ _ Shared01.fact938 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℝ))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(ParacompactSpace (sp74)) :=
  propLogic179 _ _ Shared01.fact954 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : T0Space (sp68) :=
  propLogic49 _ _ _ Shared03.fact182 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(T1Space (sp68)) :=
  have _h2632 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2633 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(T2Space (sp68)) :=
  have _h2636 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2637 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact75 («conditional_rule.product-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(T25Space (sp68)) :=
  have _h2640 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2641 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact77 («conditional_rule.product-urysohn» (X := (TopologyByExample.HalfDisc))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  have _h2644 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2645 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact79 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(RegularSpace (sp68)) :=
  have _h2648 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2649 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact162 («conditional_rule.product-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(CompletelyRegularSpace (sp68)) :=
  have _h2652 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2653 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact168 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(NormalSpace (sp68)) :=
  have _h2656 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact166 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(CompletelyNormalSpace (sp68)) :=
  have _h2659 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact167 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(PerfectlyNormalSpace (sp68)) :=
  have _h2662 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact180 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : PreconnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact169 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact153 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : TopologyByExample.ArcConnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact154 Shared01.fact936 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : LocallyConnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact178 Shared01.fact952 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : LocallyPathConnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact177 Shared01.fact951 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (TopologyByExample.HalfDisc))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : TopologyByExample.LocallyArcConnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared03.fact176 Shared01.fact950 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (Topology.WithUpper ℝ)))

private theorem fact1278 : ¬(Subsingleton TopologyByExample.HalfDisc) :=
  propLogic1 _ _ Shared03.fact157 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic194 _ _ _ fact1278 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1279 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h2683 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2684 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact156 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  have _h2687 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2688 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact184 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TotallyDisconnectedSpace (sp68)) :=
  have _h2691 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2692 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact183 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TotallySeparatedSpace (sp68)) :=
  have _h2695 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2696 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact185 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h2699 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2700 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact186 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  have _h2703 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2704 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact181 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(DiscreteTopology (sp68)) :=
  have _h2707 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact172 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  have _h2710 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2711 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact163 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  have _h2714 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2715 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact164 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologyByExample.CountablyMetacompactSpace (sp68)) :=
  have _h2718 : Nonempty TopologyByExample.HalfDisc := condition1051
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(CompactSpace (sp68)) :=
  have _h2721 : Nonempty TopologyByExample.HalfDisc := condition1051
  have _h2722 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact160 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(ParacompactSpace (sp68)) :=
  have _h2725 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact179 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HalfDisc)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(T0Space (sp51)) :=
  have _h2728 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2729 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(T1Space (sp51)) :=
  have _h2732 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2733 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(T2Space (sp51)) :=
  have _h2736 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2737 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(T25Space (sp51)) :=
  have _h2740 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2741 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  have _h2744 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2745 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : RegularSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact704 Shared00.fact983 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : CompletelyRegularSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact681 Shared00.fact970 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(NormalSpace (sp51)) :=
  have _h2752 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ fact409 («conditional_rule.product-normal-second-factor» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(CompletelyNormalSpace (sp51)) :=
  have _h2755 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ fact412 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(PerfectlyNormalSpace (sp51)) :=
  have _h2758 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ fact415 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : PreconnectedSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact615 Shared00.fact971 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact634 Shared00.fact968 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : TopologyByExample.ArcConnectedSpace (sp51) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared00.fact969 fact54
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : LocallyConnectedSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact631 Shared00.fact982 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : LocallyPathConnectedSpace (sp51) :=
  propLogic49 _ _ _ Shared03.fact630 Shared00.fact980 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : TopologyByExample.LocallyArcConnectedSpace (sp51) :=
  have _h2771 : Nontrivial TopologyByExample.RealsContinuumPower := condition531
  propLogic131 _ _ _ _ Shared00.fact969 Shared00.fact981 Shared03.fact596
    («conditional_rule.product-indiscrete-locally-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic194 _ _ _ Shared03.fact597 Shared00.fact984
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1309 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h2778 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2779 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic93 _ _ _ fact64 («conditional_rule.product-strongly-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  have _h2782 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2783 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TotallyDisconnectedSpace (sp51)) :=
  have _h2786 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2787 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TotallySeparatedSpace (sp51)) :=
  have _h2790 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2791 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(ZeroDimensionalSpace (sp51)) :=
  have _h2794 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2795 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic93 _ _ _ fact702 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  have _h2798 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2799 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(DiscreteTopology (sp51)) :=
  have _h2802 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  have _h2805 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2806 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  have _h2809 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2810 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologyByExample.CountablyMetacompactSpace (sp51)) :=
  have _h2813 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ Shared00.fact972 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(CompactSpace (sp51)) :=
  have _h2816 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2817 : Nonempty TopologyByExample.RealsContinuumPower := condition46
  propLogic93 _ _ _ fact449 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(ParacompactSpace (sp51)) :=
  have _h2820 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ fact452 («conditional_rule.product-paracompact-second-factor» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RealsContinuumPower) :=
  propLogic8 _ _ _ Shared00.fact968 fact64 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RealsContinuumPower) :=
  propLogic8 _ _ _ Shared00.fact982 fact64 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.RealsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : T0Space (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact216 Shared01.fact990
    («conditional_rule.wedge-t0» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(T1Space (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact308 («conditional_rule.wedge-t1» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(T2Space (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact312 («conditional_rule.wedge-t2» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(T25Space (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact315 («conditional_rule.wedge-urysohn» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic150 _ _ _ _ _ fact218 Shared01.fact369 fact319
    («conditional_rule.wedge-functionally-hausdorff» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(RegularSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact322 («conditional_rule.wedge-regular» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic150 _ _ _ _ _ fact218 Shared01.fact369 fact325
    («conditional_rule.wedge-completely-regular» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : NormalSpace (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact329 Shared01.fact387
    («conditional_rule.wedge-normal» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic122 _ _ _ _ _ fact218 Shared01.fact369 Shared01.fact381
    («conditional_rule.wedge-completely-normal» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact1000
    («conditional_rule.wedge-perfectly-normal» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : PreconnectedSpace (sp21) :=
  propLogic121 _ _ _ _ _ fact218 Shared01.fact369 fact254 Shared01.fact370
    («conditional_rule.wedge-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact253 Shared01.fact372
    («conditional_rule.wedge-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : TopologyByExample.ArcConnectedSpace (sp21) :=
  propLogic121 _ _ _ _ _ fact218 Shared01.fact369 fact252 Shared01.fact373
    («conditional_rule.wedge-arc-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : LocallyConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact1009 Shared01.fact402
    («conditional_rule.wedge-locally-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : LocallyPathConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact262 Shared01.fact371
    («conditional_rule.wedge-locally-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : TopologyByExample.LocallyArcConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ fact218 Shared01.fact369 fact261 Shared01.fact994
    («conditional_rule.wedge-locally-arc-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

private theorem fact1341 : ¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper (Icc (0 : ℝ)
    1))) :=
  propLogic38 _ _ _ fact261 fact264 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

private theorem fact1342 : ¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper (Icc (0 : ℝ)
    1))) :=
  propLogic1 _ _ fact1341 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h2863 : Nontrivial TopologyByExample.RudinArcSpace := condition199
  propLogic69 _ _ _ _ _ _ fact218 Shared01.fact369 fact254 Shared01.fact370 fact1342
    («conditional_rule.wedge-not-biconnected-left» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1343 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic125 _ _ _ _ _ fact218 Shared01.fact369 Shared01.fact997
    («conditional_rule.wedge-strongly-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact265
    («conditional_rule.wedge-totally-path-disconnected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(TotallyDisconnectedSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic0 _ _ fact265 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact1347
    («conditional_rule.wedge-totally-disconnected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(TotallySeparatedSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic1 _ _ fact312 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact1349
    («conditional_rule.wedge-totally-separated» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(ZeroDimensionalSpace (Topology.WithUpper (Icc (0 : ℝ) 1))) :=
  propLogic9 _ _ _ fact254 fact306 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact1351
    («conditional_rule.wedge-zero-dimensional» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact263 («conditional_rule.wedge-scattered» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(DiscreteTopology (sp21)) :=
  propLogic150 _ _ _ _ _ fact218 Shared01.fact369 fact264 («conditional_rule.wedge-discrete» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper (Icc (0 : ℝ)
    1))) :=
  propLogic0 _ _ fact312 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic124 _ _ _ _ _ fact218 Shared01.fact369 fact1355 («conditional_rule.wedge-metrizable» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper (Icc
    (0 : ℝ) 1))) :=
  propLogic0 _ _ fact1355 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic150 _ _ _ _ _ fact218 Shared01.fact369 fact1357
    («conditional_rule.wedge-completely-metrizable» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(TopologyByExample.CountablyMetacompactSpace (sp21)) :=
  propLogic122 _ _ _ _ _ fact218 Shared01.fact369 Shared01.fact376
    («conditional_rule.wedge-countably-metacompact» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(CompactSpace (sp21)) :=
  propLogic122 _ _ _ _ _ fact218 Shared01.fact369 Shared01.fact379
    («conditional_rule.wedge-compact» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(ParacompactSpace (sp21)) :=
  propLogic125 _ _ _ _ _ fact218 Shared01.fact369 Shared01.fact406
    («conditional_rule.wedge-paracompact» (X := (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(T0Space (sp60)) :=
  have _h2902 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2903 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(T1Space (sp60)) :=
  have _h2906 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2907 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(T2Space (sp60)) :=
  have _h2910 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2911 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(T25Space (sp60)) :=
  have _h2914 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2915 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h2918 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2919 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : RegularSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact704 Shared01.fact409 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : CompletelyRegularSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact681 Shared01.fact389 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : NormalSpace (sp60) :=
  have _h2926 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic45 _ _ _ Shared03.fact596 Shared01.fact387
    («conditional_rule.product-indiscrete-left-normal» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(CompletelyNormalSpace (sp60)) :=
  have _h2929 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ Shared01.fact381 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h2932 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ Shared01.fact382 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : PreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact615 Shared01.fact370 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : TopologyByExample.PathPreconnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact634 Shared01.fact372 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : TopologyByExample.ArcConnectedSpace (sp60) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared01.fact373 Shared01.fact999
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : LocallyConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact631 Shared01.fact402 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : LocallyPathConnectedSpace (sp60) :=
  propLogic49 _ _ _ Shared03.fact630 Shared01.fact371 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : TopologyByExample.LocallyArcConnectedSpace (sp60) :=
  have _h2945 : Nontrivial TopologyByExample.RudinArcSpace := condition199
  propLogic131 _ _ _ _ Shared01.fact373 Shared01.fact994 Shared03.fact596
    («conditional_rule.product-indiscrete-locally-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinArcSpace)))

private theorem fact1378 : ¬(Subsingleton TopologyByExample.RudinArcSpace) :=
  propLogic1 _ _ Shared01.fact989 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic194 _ _ _ Shared03.fact597 fact1378
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact1379 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h2954 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2955 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic93 _ _ _ Shared01.fact997 («conditional_rule.product-strongly-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  have _h2958 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2959 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h2962 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2963 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h2966 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2967 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h2970 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2971 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic93 _ _ _ Shared01.fact1002 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  have _h2974 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2975 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(DiscreteTopology (sp60)) :=
  have _h2978 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h2981 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2982 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h2985 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2986 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(TopologyByExample.CountablyMetacompactSpace (sp60)) :=
  have _h2989 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ Shared01.fact376 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(CompactSpace (sp60)) :=
  have _h2992 : Nonempty (WithTopology Bool ⊤) := condition689
  have _h2993 : Nonempty TopologyByExample.RudinArcSpace := condition752
  propLogic93 _ _ _ Shared01.fact379 («conditional_rule.product-compact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(ParacompactSpace (sp60)) :=
  have _h2996 : Nonempty (WithTopology Bool ⊤) := condition689
  propLogic28 _ _ Shared01.fact406 («conditional_rule.product-paracompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.RudinArcSpace) :=
  propLogic38 _ _ _ Shared01.fact994 Shared01.fact989 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.RudinArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : T0Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact248 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : T1Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact230 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : T2Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact226 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : T25Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact262 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(RegularSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(NormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact246 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : PreconnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact225 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact118 fact131 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact118 fact130 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact118 fact15 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact118 fact17
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact118 fact19
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h3033 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic69 _ _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact225 Shared00.fact1002
    Shared03.fact254 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact1410 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : TopologyByExample.StronglyConnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact224 Shared00.fact1006
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(DiscreteTopology (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(CompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(ParacompactSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact118 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : T0Space (sp55) :=
  propLogic49 _ _ _ Shared02.fact538 Shared03.fact606 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1425 : Nonempty (Topology.WithUpper ℕᵒᵈ) := by
  have h3066 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h3066
  have h3067 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h3066
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h3067
  have h3065 : Nonempty (Topology.WithUpper ℕᵒᵈ) := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h3066
    let h_nonempty := h3067
    exact (inferInstance))
  exact h3065

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(T1Space (sp55)) :=
  have _h3064 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3068 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(T2Space (sp55)) :=
  have _h3071 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3072 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(T25Space (sp55)) :=
  have _h3075 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3076 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  have _h3079 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3080 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(RegularSpace (sp55)) :=
  have _h3083 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3084 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(CompletelyRegularSpace (sp55)) :=
  have _h3087 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3088 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

private theorem fact1432 : TopologyByExample.UltraconnectedSpace (sp55) :=
  propLogic49 _ _ _ Shared02.fact528 Shared03.fact612 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : NormalSpace (sp55) :=
  propLogic3 _ _ fact1432 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(CompletelyNormalSpace (sp55)) :=
  have _h3095 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(PerfectlyNormalSpace (sp55)) :=
  have _h3098 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : PreconnectedSpace (sp55) :=
  propLogic49 _ _ _ Shared02.fact530 Shared03.fact614 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : TopologyByExample.PathPreconnectedSpace (sp55) :=
  propLogic49 _ _ _ Shared02.fact529 Shared03.fact613 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

private theorem fact1438 : Countable (Topology.WithUpper ℕᵒᵈ) :=
  have h3107 : Countable ℕᵒᵈ := inferInstanceAs (Countable ℕ)
  let : Countable ℕᵒᵈ := h3107
  (by
    let X := ℕᵒᵈ
    let h_countable := h3107
    exact (TopologyByExample.RightOrderTopologies.countable))

private theorem fact1439 : Countable (sp55) :=
  propLogic49 _ _ _ Shared02.fact515 fact1438 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(DiscreteTopology (sp55)) :=
  have _h3111 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

private theorem fact1441 : ¬(Subsingleton (sp55)) :=
  propLogic1 _ _ fact1440 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic12 _ _ _ fact1439 fact1441 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(LocallyConnectedSpace (sp55)) :=
  have _h3116 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3117 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(LocallyPathConnectedSpace (sp55)) :=
  have _h3120 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3121 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1444 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic194 _ _ _ Shared02.fact517 Shared03.fact607
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1446 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : TopologyByExample.StronglyConnectedSpace (sp55) :=
  propLogic49 _ _ _ Shared02.fact536 Shared03.fact649 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  have _h3132 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3133 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(TotallyDisconnectedSpace (sp55)) :=
  have _h3136 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3137 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(TotallySeparatedSpace (sp55)) :=
  have _h3140 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3141 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(ZeroDimensionalSpace (sp55)) :=
  have _h3144 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3145 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  have _h3148 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3149 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  have _h3152 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3153 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  have _h3156 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3157 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic68 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.CountablyMetacompactSpace (sp55)) :=
  have _h3160 : Nonempty TopologyByExample.IntegerBroom := condition227
  propLogic28 _ _ Shared03.fact617 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(CompactSpace (sp55)) :=
  have _h3163 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3164 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic93 _ _ _ Shared03.fact591 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(ParacompactSpace (sp55)) :=
  have _h3167 : Nonempty TopologyByExample.IntegerBroom := condition227
  propLogic28 _ _ Shared03.fact642 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : T0Space TopologyByExample.ReverseNatExtensionCantor :=
    TopologyByExample.ReverseNatExtensionCantor.t0Space

private theorem fact1460 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor :=
    TopologyByExample.ReverseNatExtensionCantor.ultraconnectedSpace

private theorem fact1461 : ∀ s : Set TopologyByExample.ReverseNatExtensionCantor, s.Infinite → ∃
    x, AccPt x (𝓟 s) :=
  propLogic3 _ _ fact1460 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
    TopologyByExample.ReverseNatExtensionCantor.not_countablyMetacompactSpace

private theorem fact1463 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1462 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

private theorem fact1464 : ¬(CountablyCompactSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1463 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(T1Space TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic10 _ _ _ fact1461 fact1464 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor :=
  propLogic3 _ _ fact1460 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
    TopologyByExample.ReverseNatExtensionCantor.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(T2Space TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic10 _ _ _ fact1466 fact1467 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(T25Space TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1468 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor :=
  propLogic3 _ _ fact1460 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
    TopologyByExample.ReverseNatExtensionCantor.not_biconnectedSpace

private theorem fact1472 : ¬(Subsingleton TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1471 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic12 _ _ _ fact1470 fact1472 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(RegularSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic12 _ _ _ fact1459 fact1469 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(CompletelyRegularSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic38 _ _ _ fact1459 fact1473 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : CompletelyNormalSpace TopologyByExample.ReverseNatExtensionCantor :=
    TopologyByExample.ReverseNatExtensionCantor.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : NormalSpace TopologyByExample.ReverseNatExtensionCantor :=
  propLogic4 _ _ fact1476 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(PerfectlyNormalSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1463 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : PreconnectedSpace TopologyByExample.ReverseNatExtensionCantor :=
  propLogic3 _ _ fact1466 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(LocallyConnectedSpace TopologyByExample.ReverseNatExtensionCantor) :=
    TopologyByExample.ReverseNatExtensionCantor.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1480 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic7 _ _ _ fact1460 fact1467 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1471 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic48 _ _ _ fact1466 fact1472 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(TotallyDisconnectedSpace TopologyByExample.ReverseNatExtensionCantor)
    :=
  propLogic0 _ _ fact1484 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(TotallySeparatedSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1468 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

private theorem fact1487 : ¬(IndiscreteTopology TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1481 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(ZeroDimensionalSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic9 _ _ _ fact1479 fact1487 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
    TopologyByExample.ReverseNatExtensionCantor.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(DiscreteTopology TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1480 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1468 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1491 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(CompactSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic0 _ _ fact1464 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(ParacompactSpace TopologyByExample.ReverseNatExtensionCantor) :=
  propLogic1 _ _ fact1463 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.ReverseNatExtensionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : T0Space (sp49) :=
  propLogic49 _ _ _ Shared03.fact741 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (Topology.WithUpper ℝ)))

private theorem condition1496 : Nonempty TopologyByExample.HewittCondensedComb := by
  have h3228 : Nonempty TopologyByExample.HewittCondensedComb := inferInstance
  exact h3228

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(T1Space (sp49)) :=
  have _h3229 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3230 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(T2Space (sp49)) :=
  have _h3233 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3234 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact75 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(T25Space (sp49)) :=
  have _h3237 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3238 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact77 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  have _h3241 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3242 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact743 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(RegularSpace (sp49)) :=
  have _h3245 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3246 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact83 («conditional_rule.product-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(CompletelyRegularSpace (sp49)) :=
  have _h3249 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3250 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact744 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(NormalSpace (sp49)) :=
  have _h3253 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared03.fact727 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(CompletelyNormalSpace (sp49)) :=
  have _h3256 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact260 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(PerfectlyNormalSpace (sp49)) :=
  have _h3259 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact270 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : PreconnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared01.fact261 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : TopologyByExample.PathPreconnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared01.fact240 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : TopologyByExample.ArcConnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared01.fact241 Shared01.fact936 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(LocallyConnectedSpace (sp49)) :=
  have _h3268 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3269 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact723 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(LocallyPathConnectedSpace (sp49)) :=
  have _h3272 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3273 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared03.fact724 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1510 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic194 _ _ _ Shared03.fact742 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1512 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : TopologyByExample.StronglyConnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared03.fact720 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  have _h3284 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3285 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact266 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TotallyDisconnectedSpace (sp49)) :=
  have _h3288 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3289 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact272 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(TotallySeparatedSpace (sp49)) :=
  have _h3292 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3293 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact273 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(ZeroDimensionalSpace (sp49)) :=
  have _h3296 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3297 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact275 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  have _h3300 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3301 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact271 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(DiscreteTopology (sp49)) :=
  have _h3304 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact263 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  have _h3307 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3308 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact252 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  have _h3311 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3312 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact253 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(TopologyByExample.CountablyMetacompactSpace (sp49)) :=
  have _h3315 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(CompactSpace (sp49)) :=
  have _h3318 : Nonempty TopologyByExample.HewittCondensedComb := condition1496
  have _h3319 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact250 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(ParacompactSpace (sp49)) :=
  have _h3322 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact269 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : T0Space (sp59) :=
  propLogic49 _ _ _ Shared02.fact538 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(T1Space (sp59)) :=
  have _h3327 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3328 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(T2Space (sp59)) :=
  have _h3331 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3332 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(T25Space (sp59)) :=
  have _h3335 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3336 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h3339 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3340 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact537 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(RegularSpace (sp59)) :=
  have _h3343 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3344 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(CompletelyRegularSpace (sp59)) :=
  have _h3347 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3348 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

private theorem fact1533 : TopologyByExample.UltraconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact528 Shared01.fact948 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : NormalSpace (sp59) :=
  propLogic3 _ _ fact1533 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(CompletelyNormalSpace (sp59)) :=
  have _h3355 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h3358 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : PreconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact530 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact529 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic130 _ _ _ _ Shared02.fact528 Shared01.fact936 Shared01.fact959
    («conditional_rule.product-ultraconnected-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(LocallyConnectedSpace (sp59)) :=
  have _h3367 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3368 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(LocallyPathConnectedSpace (sp59)) :=
  have _h3371 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3372 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1541 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic194 _ _ _ Shared02.fact517 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1543 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : TopologyByExample.StronglyConnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact536 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.IntegerBroom))
    (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h3383 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3384 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h3387 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3388 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact551 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h3391 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3392 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact553 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h3395 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3396 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h3399 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3400 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact547 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(DiscreteTopology (sp59)) :=
  have _h3403 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact535 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h3406 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3407 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact543 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h3410 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3411 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact523 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.CountablyMetacompactSpace (sp59)) :=
  have _h3414 : Nonempty TopologyByExample.IntegerBroom := condition227
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(CompactSpace (sp59)) :=
  have _h3417 : Nonempty TopologyByExample.IntegerBroom := condition227
  have _h3418 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ Shared01.fact938 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(ParacompactSpace (sp59)) :=
  have _h3421 : Nonempty TopologyByExample.IntegerBroom := condition227
  propLogic28 _ _ Shared01.fact954 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : T0Space (sp65) :=
  propLogic49 _ _ _ Shared02.fact839 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(T1Space (sp65)) :=
  have _h3426 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3427 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ Shared01.fact958 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(T2Space (sp65)) :=
  have _h3430 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3431 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ fact75 («conditional_rule.product-t2» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(T25Space (sp65)) :=
  have _h3434 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3435 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact483 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  have _h3438 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3439 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact484 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(RegularSpace (sp65)) :=
  have _h3442 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3443 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact807 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(CompletelyRegularSpace (sp65)) :=
  have _h3446 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3447 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact808 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(NormalSpace (sp65)) :=
  have _h3450 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact809 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(CompletelyNormalSpace (sp65)) :=
  have _h3453 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact810 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(PerfectlyNormalSpace (sp65)) :=
  have _h3456 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact492 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : PreconnectedSpace (sp65) :=
  propLogic49 _ _ _ Shared02.fact820 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h3461 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3462 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact491 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1568 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : LocallyConnectedSpace (sp65) :=
  propLogic49 _ _ _ Shared02.fact826 Shared01.fact952 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(LocallyPathConnectedSpace (sp65)) :=
  have _h3469 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3470 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact828 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1571 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic194 _ _ _ Shared02.fact822 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1573 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : TopologyByExample.StronglyConnectedSpace (sp65) :=
  propLogic49 _ _ _ Shared01.fact494 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  have _h3481 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3482 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic93 _ _ _ Shared01.fact959 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(TotallyDisconnectedSpace (sp65)) :=
  have _h3485 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3486 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact496 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(TotallySeparatedSpace (sp65)) :=
  have _h3489 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3490 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact497 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h3493 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3494 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact498 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  have _h3497 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3498 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared02.fact836 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(DiscreteTopology (sp65)) :=
  have _h3501 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared02.fact823 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  have _h3504 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3505 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact472 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  have _h3508 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3509 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact473 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.CountablyMetacompactSpace (sp65)) :=
  have _h3512 : Nonempty TopologyByExample.KirchSpace := condition372
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(CompactSpace (sp65)) :=
  have _h3515 : Nonempty TopologyByExample.KirchSpace := condition372
  have _h3516 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic68 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(ParacompactSpace (sp65)) :=
  have _h3519 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : T0Space TopologyByExample.ReverseNatExtensionBernstein :=
    TopologyByExample.ReverseNatExtensionBernstein.t0Space

private theorem fact1588 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein :=
    TopologyByExample.ReverseNatExtensionBernstein.ultraconnectedSpace

private theorem fact1589 : ∀ s : Set TopologyByExample.ReverseNatExtensionBernstein, s.Infinite →
    ∃ x, AccPt x (𝓟 s) :=
  propLogic3 _ _ fact1588 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
    TopologyByExample.ReverseNatExtensionBernstein.not_countablyMetacompactSpace

private theorem fact1591 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1590 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

private theorem fact1592 : ¬(CountablyCompactSpace TopologyByExample.ReverseNatExtensionBernstein)
    :=
  propLogic0 _ _ fact1591 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(T1Space TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic10 _ _ _ fact1589 fact1592 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein :=
  propLogic3 _ _ fact1588 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
    TopologyByExample.ReverseNatExtensionBernstein.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(T2Space TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic10 _ _ _ fact1594 fact1595 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(T25Space TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1596 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein :=
  propLogic3 _ _ fact1588 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
    TopologyByExample.ReverseNatExtensionBernstein.not_biconnectedSpace

private theorem fact1600 : ¬(Subsingleton TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1599 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic12 _ _ _ fact1598 fact1600 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
    TopologyByExample.ReverseNatExtensionBernstein.not_locallyPathConnectedSpace

private theorem fact1603 : ¬(IndiscreteTopology TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic0 _ _ fact1602 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.ReverseNatExtensionBernstein)))

private theorem fact1604 : ¬(R0Space TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic7 _ _ _ fact1588 fact1603 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(RegularSpace TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1604 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(CompletelyRegularSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic2 _ _ _ fact1598 fact1603 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : CompletelyNormalSpace TopologyByExample.ReverseNatExtensionBernstein :=
    TopologyByExample.ReverseNatExtensionBernstein.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : NormalSpace TopologyByExample.ReverseNatExtensionBernstein :=
  propLogic4 _ _ fact1607 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(PerfectlyNormalSpace TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1591 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : PreconnectedSpace TopologyByExample.ReverseNatExtensionBernstein :=
  propLogic3 _ _ fact1594 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : LocallyConnectedSpace TopologyByExample.ReverseNatExtensionBernstein :=
    TopologyByExample.ReverseNatExtensionBernstein.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic0 _ _ fact1602 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1599 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic48 _ _ _ fact1594 fact1600 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
    TopologyByExample.ReverseNatExtensionBernstein.not_scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(DiscreteTopology TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic0 _ _ fact1615 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(TotallyDisconnectedSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic27 _ _ _ fact1611 fact1616 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TotallySeparatedSpace TopologyByExample.ReverseNatExtensionBernstein)
    :=
  propLogic1 _ _ fact1596 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(ZeroDimensionalSpace TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic9 _ _ _ fact1611 fact1602 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic0 _ _ fact1596 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic8 _ _ _ fact1611 fact1602 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(CompactSpace TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic0 _ _ fact1592 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(ParacompactSpace TopologyByExample.ReverseNatExtensionBernstein) :=
  propLogic1 _ _ fact1591 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.ReverseNatExtensionBernstein)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : T0Space (sp63) :=
  propLogic14 _ _ Shared01.fact957 («conditional_rule.closed-extension-t0» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(T1Space (sp63)) :=
  have _h3580 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(T2Space (sp63)) :=
  have _h3583 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(T25Space (sp63)) :=
  propLogic1 _ _ fact1626 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic0 _ _ fact1627 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(RegularSpace (sp63)) :=
  have _h3590 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic0 _ _ fact1629 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp63)))

private theorem fact1631 : TopologyByExample.UltraconnectedSpace (sp63) :=
  propLogic14 _ _ Shared01.fact948 («conditional_rule.closed-extension-ultraconnected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : NormalSpace (sp63) :=
  propLogic3 _ _ fact1631 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp63)))

private theorem fact1633 : TopologyByExample.HereditarilyConnectedSpace (sp63) :=
  propLogic14 _ _ Shared01.fact940 («conditional_rule.closed-extension-hereditarily-connected» (X
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : CompletelyNormalSpace (sp63) :=
  propLogic3 _ _ fact1633 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h3603 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : PreconnectedSpace (sp63) :=
  propLogic3 _ _ fact1636 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  have _h3610 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : LocallyPathConnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : LocallyConnectedSpace (sp63) :=
  propLogic3 _ _ fact1639 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  have _h3617 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℝ)) :=
  propLogic66 _ _ _ Shared01.fact936 Shared01.fact956 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic182 _ _ _ Shared01.fact943 fact1642
    («conditional_rule.closed-extension-biconnected-reflection» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic62 _ _ fact102 («conditional_rule.closed-extension-dispersion-point» (X :=
    (Topology.WithUpper ℝ)))

private theorem fact1645 : PreirreducibleSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : TopologyByExample.StronglyConnectedSpace (sp63) :=
  propLogic4 _ _ fact1645 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic1 _ _ fact1625 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h3632 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h3635 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h3638 : Nonempty (Topology.WithUpper ℝ) := condition91
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic13 _ _ fact110 («conditional_rule.closed-extension-scattered» (X := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact1650 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ fact1626 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact1653 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

private theorem fact1655 : ¬(CountablyCompactSpace (sp63)) :=
  propLogic13 _ _ Shared01.fact937 («conditional_rule.closed-extension-countably-compact» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.CountablyMetacompactSpace (sp63)) :=
  propLogic7 _ _ _ fact1631 fact1655 (fun _ _ ↦
    «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(CompactSpace (sp63)) :=
  propLogic13 _ _ Shared01.fact938 («conditional_rule.closed-extension-compact» (X :=
    (Topology.WithUpper ℝ)))

private theorem fact1658 : ¬(TopologyByExample.CountablyParacompactSpace (sp63)) :=
  propLogic39 _ _ _ fact1645 fact1655 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(ParacompactSpace (sp63)) :=
  propLogic1 _ _ fact1658 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℝ)) :=
  propLogic1 _ _ fact1642 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : T0Space (sp37) :=
  propLogic5 _ _ _ Shared00.fact1012 Shared02.fact1115 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : T1Space (sp37) :=
  propLogic5 _ _ _ Shared00.fact1011 Shared02.fact1105 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : T2Space (sp37) :=
  propLogic5 _ _ _ Shared00.fact994 Shared02.fact1097 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : T25Space (sp37) :=
  propLogic5 _ _ _ Shared00.fact993 Shared02.fact1131 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

private theorem condition1665 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h3670 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h3670

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  have _h3669 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3671 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1007 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(RegularSpace (sp37)) :=
  have _h3674 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3675 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1000 («conditional_rule.product-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(CompletelyRegularSpace (sp37)) :=
  have _h3678 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3679 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1001 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(NormalSpace (sp37)) :=
  have _h3682 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic28 _ _ Shared00.fact997 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(CompletelyNormalSpace (sp37)) :=
  have _h3685 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic28 _ _ Shared00.fact998 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(PerfectlyNormalSpace (sp37)) :=
  have _h3688 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic28 _ _ Shared00.fact1010 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(PreconnectedSpace (sp37)) :=
  have _h3691 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3692 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic97 _ _ _ Shared02.fact1112 («conditional_rule.product-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h3695 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3696 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ fact131 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact1673 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(LocallyConnectedSpace (sp37)) :=
  have _h3701 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3702 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ fact15 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(LocallyPathConnectedSpace (sp37)) :=
  have _h3705 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3706 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ fact17 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact1676 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic167 _ _ _ Shared00.fact996 Shared02.fact1111
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact1678 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h3715 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3716 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic97 _ _ _ Shared02.fact1128 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : TopologyByExample.TotallyPathDisconnectedSpace (sp37) :=
  propLogic5 _ _ _ Shared00.fact1014 Shared02.fact1121 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(TotallyDisconnectedSpace (sp37)) :=
  have _h3721 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3722 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1013 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TotallySeparatedSpace (sp37)) :=
  have _h3725 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3726 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1015 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(ZeroDimensionalSpace (sp37)) :=
  have _h3729 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3730 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1016 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  have _h3733 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3734 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact990 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(DiscreteTopology (sp37)) :=
  have _h3737 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic28 _ _ Shared00.fact1005 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  have _h3740 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3741 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact1008 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  have _h3744 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3745 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ Shared00.fact991 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  have _h3748 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared02.fact1114 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(CompactSpace TopologyByExample.RoyLattice.Space) :=
  propLogic85 _ _ _ _ Shared00.fact994 Shared00.fact988 Shared00.fact990 (fun _ _ _ ↦
    «conditional_rule.compact-t2-countable-implies-scattered» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(CompactSpace (sp37)) :=
  have _h3753 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h3754 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic100 _ _ _ fact1690 («conditional_rule.product-compact» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(ParacompactSpace (sp37)) :=
  have _h3757 : Nonempty TopologyByExample.RudinDowker.Space := condition1665
  propLogic28 _ _ Shared00.fact1009 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RefinedErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : T25Space TopologyByExample.RefinedErdosInfinity :=
  propLogic4 _ _ fact1693 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : T2Space TopologyByExample.RefinedErdosInfinity :=
  propLogic3 _ _ fact1694 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : T1Space TopologyByExample.RefinedErdosInfinity :=
  propLogic3 _ _ fact1695 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

private theorem condition1697 : Nonempty TopologyByExample.RefinedErdosInfinity := by
  have h3767 : Nonempty TopologyByExample.RefinedErdosInfinity := inferInstance
  exact h3767

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : TopologyByExample.HasClosedPoint TopologyByExample.RefinedErdosInfinity
    :=
  have _h3768 : Nonempty TopologyByExample.RefinedErdosInfinity := condition1697
  propLogic3 _ _ fact1696 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : TopologyByExample.HasDispersionPoint
    TopologyByExample.RefinedErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : TopologyByExample.BiconnectedSpace
    TopologyByExample.RefinedErdosInfinity :=
  propLogic3 _ _ fact1699 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(SigmaCompactSpace TopologyByExample.RefinedErdosInfinity) :=
    TopologyByExample.RefinedErdosInfinity.not_sigmaCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(CompactSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact1701 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

private theorem fact1703 : ¬(Finite TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact1702 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : T0Space TopologyByExample.RefinedErdosInfinity :=
  propLogic189 _ _ _ fact1700 fact1703 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X :=
    (TopologyByExample.RefinedErdosInfinity)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : T0Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact520 fact1704
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : T1Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact515 fact1696
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : T2Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact506 fact1695
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : T25Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact536 fact1694
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : TopologyByExample.FunctionallyHausdorffSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact521 fact1693
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

private theorem fact1710 : ¬(TopologyByExample.SemiregularSpace
    TopologyByExample.RefinedErdosInfinity) :=
    TopologyByExample.RefinedErdosInfinity.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(RegularSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact1710 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(RegularSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared01.fact523 fact1698 fact1711 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(CompletelyRegularSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact1711 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic71 _ _ _ _ _ Shared01.fact523 fact1698 fact1713
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterRudinBouquet)) (Y
    := (TopologyByExample.RefinedErdosInfinity)))

private theorem fact1715 : R0Space TopologyByExample.RefinedErdosInfinity :=
  propLogic3 _ _ fact1696 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(NormalSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic39 _ _ _ fact1715 fact1713 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(NormalSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared01.fact523 fact1698 fact1716 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact501
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterRudinBouquet)) (Y
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact511
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : PreconnectedSpace TopologyByExample.RefinedErdosInfinity :=
  propLogic4 _ _ fact1700 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : PreconnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact518 fact1720
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact531
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact505
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(LocallyConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact526
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterRudinBouquet)) (Y
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact528
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact525
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : TopologyByExample.HasDispersionPoint (sp16) :=
  propLogic210 _ _ _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact515 fact1696 Shared01.fact499
    fact1699 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : TopologyByExample.BiconnectedSpace (sp16) :=
  propLogic3 _ _ fact1727 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact534
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterRudinBouquet)) (Y
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RefinedErdosInfinity :=
  propLogic41 _ _ _ fact1700 fact1695 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : TopologyByExample.TotallyPathDisconnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact527 fact1730
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterRudinBouquet)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact532
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact535
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterRudinBouquet)) (Y
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact537
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact533
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(DiscreteTopology (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact503
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact512
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact513
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact507
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterRudinBouquet))
    (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(CompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact510
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(ParacompactSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared01.fact523 fact1698 Shared01.fact529
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterRudinBouquet)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : T0Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact314 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : T1Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact313 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : T2Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact329 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : T25Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact328 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(RegularSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(NormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact311 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact307 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 fact118 fact15 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h3882 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic69 _ _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact307 Shared00.fact1002
    Shared03.fact320 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact1758 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : TopologyByExample.StronglyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact306 Shared00.fact1006
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : TopologyByExample.TotallyPathDisconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact297 Shared00.fact1014
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologyByExample.CountablyMetacompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(CompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(ParacompactSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 fact118 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : T0Space (sp67) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared03.fact606 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(T1Space (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic204 _ _ _ _ Shared01.fact983 Shared03.fact619 Shared03.fact607 (fun _ _ _ ↦
    «conditional_rule.scattered-t1-rigid-implies-subsingleton» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(T1Space (sp67)) :=
  propLogic93 _ _ _ fact1773 («conditional_rule.sum-t1» (X := (TopologyByExample.OmegaOne)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(T2Space (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact1773 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(T2Space (sp67)) :=
  propLogic93 _ _ _ fact1775 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOne)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(T25Space (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact1775 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(T25Space (sp67)) :=
  propLogic93 _ _ _ fact1777 («conditional_rule.sum-urysohn» (X := (TopologyByExample.OmegaOne)) (Y
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper
    ℕᵒᵈ)) :=
  propLogic12 _ _ _ Shared03.fact649 Shared03.fact607 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic93 _ _ _ fact1779 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(RegularSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact609 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(CompletelyRegularSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact610 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : NormalSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact1157 Shared03.fact639 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : CompletelyNormalSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact1156 Shared03.fact603 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(PerfectlyNormalSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(PreconnectedSpace (sp67)) :=
  have _h3939 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h3940 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h3943 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h3944 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact1787 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(LocallyConnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic68 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact1786 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact1792 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h3959 : Nonempty TopologyByExample.OmegaOne := condition90
  have _h3960 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper
    ℕᵒᵈ)) :=
  propLogic1 _ _ fact1773 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic93 _ _ _ fact1795 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TotallyDisconnectedSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact1773 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic93 _ _ _ fact1797 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TotallySeparatedSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ fact1775 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic93 _ _ _ fact1799 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact665 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : TopologyByExample.ScatteredSpace (sp67) :=
  propLogic137 _ _ _ Shared03.fact1151 Shared01.fact983 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(DiscreteTopology (sp67)) :=
  propLogic68 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic93 _ _ _ Shared03.fact617 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(CompactSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(ParacompactSpace (sp67)) :=
  propLogic68 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : T0Space (sp50) :=
  propLogic137 _ _ _ Shared03.fact901 Shared03.fact606 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(T1Space (sp50)) :=
  propLogic68 _ _ _ Shared00.fact532 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(T2Space (sp50)) :=
  propLogic68 _ _ _ Shared00.fact524 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(T25Space (sp50)) :=
  propLogic68 _ _ _ Shared00.fact534 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact522 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(RegularSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact528 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(CompletelyRegularSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact515 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(NormalSpace (sp50)) :=
  propLogic68 _ _ _ Shared03.fact877 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic68 _ _ _ Shared03.fact878 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact527 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

private theorem condition1819 : Nonempty TopologyByExample.KhalimskyOmegaOne := by
  have h4011 : Nonempty TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h4011

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(PreconnectedSpace (sp50)) :=
  have _h4012 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1819
  have _h4013 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h4016 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1819
  have _h4017 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact1821 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : LocallyConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared03.fact891 Shared03.fact629 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared03.fact888 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared03.fact889 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic0 _ _ fact1820 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic8 _ _ _ fact1823 fact1821 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h4032 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1819
  have _h4033 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact530 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact531 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact533 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact519 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : TopologyByExample.ScatteredSpace (sp50) :=
  propLogic137 _ _ _ Shared03.fact869 Shared01.fact983 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(DiscreteTopology (sp50)) :=
  propLogic68 _ _ _ Shared00.fact520 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact525 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact509 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologyByExample.CountablyMetacompactSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact617 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(CompactSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact591 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(ParacompactSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : T0Space (sp54) :=
  propLogic137 _ _ _ Shared03.fact1029 Shared03.fact606 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(T1Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(T2Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(T25Space (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(RegularSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : NormalSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1037 Shared03.fact639 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(PreconnectedSpace (sp54)) :=
  have _h4078 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4079 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h4082 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4083 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact1851 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : LocallyConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1035 Shared03.fact629 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : LocallyPathConnectedSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1036 Shared03.fact628
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact1850 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic8 _ _ _ fact1853 fact1851 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h4098 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4099 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : TopologyByExample.ScatteredSpace (sp54) :=
  propLogic137 _ _ _ Shared03.fact1006 Shared01.fact983 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(DiscreteTopology (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic68 _ _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TopologyByExample.CountablyMetacompactSpace (sp54)) :=
  propLogic93 _ _ _ Shared03.fact617 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(CompactSpace (sp54)) :=
  propLogic93 _ _ _ Shared03.fact591 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(ParacompactSpace (sp54)) :=
  propLogic93 _ _ _ Shared03.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : T0Space (sp71) :=
  propLogic178 _ _ Shared03.fact606 Shared03.fact606 («conditional_rule.sum-t0» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(T1Space (sp71)) :=
  propLogic179 _ _ fact1773 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(T2Space (sp71)) :=
  propLogic179 _ _ fact1775 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(T25Space (sp71)) :=
  propLogic179 _ _ fact1777 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic179 _ _ fact1779 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(RegularSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact609 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℕᵒᵈ))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact610 («conditional_rule.sum-completely-regular» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : NormalSpace (sp71) :=
  propLogic178 _ _ Shared03.fact639 Shared03.fact639 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : CompletelyNormalSpace (sp71) :=
  propLogic178 _ _ Shared03.fact603 Shared03.fact603 («conditional_rule.sum-completely-normal» (X
    := (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact645 («conditional_rule.sum-perfectly-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(PreconnectedSpace (sp71)) :=
  have _h4144 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  have _h4145 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h4148 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  have _h4149 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℕᵒᵈ)) (Y :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact1881 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : LocallyConnectedSpace (sp71) :=
  propLogic178 _ _ Shared03.fact629 Shared03.fact629 («conditional_rule.sum-locally-connected» (X
    := (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : LocallyPathConnectedSpace (sp71) :=
  propLogic178 _ _ Shared03.fact628 Shared03.fact628 («conditional_rule.sum-locally-path-connected»
    (X := (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic8 _ _ _ Shared01.fact983 Shared03.fact607 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic7 _ _ _ Shared03.fact612 fact1885 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic179 _ _ fact1886 («conditional_rule.sum-locally-arc-connected» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact1880 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic8 _ _ _ fact1883 fact1881 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h4168 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  have _h4169 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℕᵒᵈ)) (Y
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic179 _ _ fact1795 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic179 _ _ fact1797 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic179 _ _ fact1799 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact665 («conditional_rule.sum-zero-dimensional» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : TopologyByExample.ScatteredSpace (sp71) :=
  propLogic178 _ _ Shared01.fact983 Shared01.fact983 («conditional_rule.sum-scattered» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(DiscreteTopology (sp71)) :=
  propLogic179 _ _ Shared03.fact621 («conditional_rule.sum-discrete» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic0 _ _ fact1775 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic179 _ _ fact1897 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper ℕᵒᵈ)) (Y
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper
    ℕᵒᵈ)) :=
  propLogic0 _ _ fact1897 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic179 _ _ fact1899 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologyByExample.CountablyMetacompactSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact617 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(CompactSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact591 («conditional_rule.sum-compact» (X := (Topology.WithUpper ℕᵒᵈ))
    (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(ParacompactSpace (sp71)) :=
  propLogic179 _ _ Shared03.fact642 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    ℕᵒᵈ)) (Y := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : TopologyByExample.ScatteredSpace
    TopologyByExample.ReverseNatExtensionOmegaOne :=
    TopologyByExample.ReverseNatExtensionOmegaOne.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : T0Space TopologyByExample.ReverseNatExtensionOmegaOne :=
  propLogic4 _ _ fact1904 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : T0Space (sp28) :=
  propLogic5 _ _ _ Shared03.fact533 fact1905 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem condition1907 : Nonempty TopologyByExample.KhalimskyLine := by
  have h4202 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h4202

private theorem condition1908 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := by
  have h4204 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne :=
    TopologyByExample.ReverseNatExtensionOmegaOne.nonempty
  exact h4204

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(T1Space (sp28)) :=
  have _h4203 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4205 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(T2Space (sp28)) :=
  have _h4208 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4209 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(T25Space (sp28)) :=
  have _h4212 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4213 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  have _h4216 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4217 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(RegularSpace (sp28)) :=
  have _h4220 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4221 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(CompletelyRegularSpace (sp28)) :=
  have _h4224 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4225 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(NormalSpace (sp28)) :=
  have _h4228 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(CompletelyNormalSpace (sp28)) :=
  have _h4231 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact532 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(PerfectlyNormalSpace (sp28)) :=
  have _h4234 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact547 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1918 : TopologyByExample.UltraconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne :=
    TopologyByExample.ReverseNatExtensionOmegaOne.ultraconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne :=
  propLogic3 _ _ fact1918 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : PreconnectedSpace TopologyByExample.ReverseNatExtensionOmegaOne :=
  propLogic3 _ _ fact1919 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : PreconnectedSpace (sp28) :=
  propLogic5 _ _ _ Shared03.fact524 fact1920 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic5 _ _ _ Shared03.fact546 fact1919 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : TopologyByExample.ScatteredSpace (sp28) :=
  propLogic5 _ _ _ Shared03.fact516 fact1904 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(DiscreteTopology (sp28)) :=
  have _h4249 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1925 : ¬(Subsingleton (sp28)) :=
  propLogic1 _ _ fact1924 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic8 _ _ _ fact1923 fact1925 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(LocallyConnectedSpace TopologyByExample.ReverseNatExtensionOmegaOne)
    := TopologyByExample.ReverseNatExtensionOmegaOne.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(LocallyConnectedSpace (sp28)) :=
  have _h4254 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4255 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic97 _ _ _ fact1927 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(LocallyPathConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1927 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(LocallyPathConnectedSpace (sp28)) :=
  have _h4260 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4261 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic97 _ _ _ fact1929 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic0 _ _ fact1930 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
    TopologyByExample.ReverseNatExtensionOmegaOne.not_biconnectedSpace

private theorem fact1933 : ¬(Subsingleton TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1932 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic167 _ _ _ Shared03.fact518 fact1933
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact1934 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne :=
  propLogic3 _ _ fact1918 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : TopologyByExample.StronglyConnectedSpace (sp28) :=
  propLogic5 _ _ _ Shared03.fact526 fact1936 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  have _h4276 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4277 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TotallyDisconnectedSpace (sp28)) :=
  have _h4280 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4281 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TotallySeparatedSpace (sp28)) :=
  have _h4284 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4285 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(ZeroDimensionalSpace (sp28)) :=
  have _h4288 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4289 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  have _h4292 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4293 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  have _h4296 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4297 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
    TopologyByExample.ReverseNatExtensionOmegaOne.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TopologyByExample.CountablyMetacompactSpace (sp28)) :=
  have _h4300 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  propLogic28 _ _ fact1944 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(CompactSpace (sp28)) :=
  have _h4303 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  have _h4304 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1947 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1944 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(ParacompactSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1947 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(ParacompactSpace (sp28)) :=
  have _h4311 : Nonempty TopologyByExample.KhalimskyLine := condition1907
  propLogic28 _ _ fact1948 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : T0Space (sp29) :=
  propLogic5 _ _ _ Shared03.fact1029 fact1905 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(T1Space (sp29)) :=
  have _h4316 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4317 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1041 («conditional_rule.product-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(T2Space (sp29)) :=
  have _h4320 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4321 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1042 («conditional_rule.product-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(T25Space (sp29)) :=
  have _h4324 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4325 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1046 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  have _h4328 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4329 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1028 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(RegularSpace (sp29)) :=
  have _h4332 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4333 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1018 («conditional_rule.product-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(CompletelyRegularSpace (sp29)) :=
  have _h4336 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4337 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1019 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1957 : TopologyByExample.UltraconnectedSpace (sp29) :=
  propLogic5 _ _ _ Shared03.fact1039 fact1918 (fun _ _ ↦
    «conditional_rule.product-ultraconnected.forward» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : NormalSpace (sp29) :=
  propLogic3 _ _ fact1957 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(CompletelyNormalSpace (sp29)) :=
  have _h4344 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact1012 («conditional_rule.product-completely-normal-first-factor» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(PerfectlyNormalSpace (sp29)) :=
  have _h4347 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact1013 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : PreconnectedSpace (sp29) :=
  propLogic5 _ _ _ Shared03.fact1022 fact1920 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic5 _ _ _ Shared03.fact1040 fact1919 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : TopologyByExample.ScatteredSpace (sp29) :=
  propLogic5 _ _ _ Shared03.fact1006 fact1904 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(DiscreteTopology (sp29)) :=
  have _h4358 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic28 _ _ Shared03.fact1027 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1965 : ¬(Subsingleton (sp29)) :=
  propLogic1 _ _ fact1964 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic8 _ _ _ fact1963 fact1965 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(LocallyConnectedSpace (sp29)) :=
  have _h4363 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4364 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic97 _ _ _ fact1927 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(LocallyPathConnectedSpace (sp29)) :=
  have _h4367 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4368 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic97 _ _ _ fact1929 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact1968 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic167 _ _ _ Shared03.fact1008 fact1933
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact1970 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : TopologyByExample.StronglyConnectedSpace (sp29) :=
  propLogic5 _ _ _ Shared03.fact1021 fact1936 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  have _h4379 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4380 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1044 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TotallyDisconnectedSpace (sp29)) :=
  have _h4383 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4384 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1043 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(TotallySeparatedSpace (sp29)) :=
  have _h4387 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4388 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1045 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(ZeroDimensionalSpace (sp29)) :=
  have _h4391 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4392 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1048 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  have _h4395 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4396 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1014 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  have _h4399 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4400 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic100 _ _ _ Shared03.fact1015 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.CountablyMetacompactSpace (sp29)) :=
  have _h4403 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  propLogic28 _ _ fact1944 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1980 : ¬(CountablyCompactSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1947 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(CompactSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1980 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(CompactSpace (sp29)) :=
  have _h4410 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  have _h4411 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic97 _ _ _ fact1981 («conditional_rule.product-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(ParacompactSpace (sp29)) :=
  have _h4414 : Nonempty TopologyByExample.PosetTwoZeros := condition721
  propLogic28 _ _ fact1948 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1984 : ∀ s : Set TopologyByExample.ReverseNatExtensionOmegaOne, s.Infinite → ∃
    x, AccPt x (𝓟 s) :=
  propLogic3 _ _ fact1918 (fun _ ↦ «conditional_rule.ultraconnected-implies-limit-point-compact» (X
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(T1Space TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic10 _ _ _ fact1984 fact1980 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic8 _ _ _ fact1904 fact1933 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(T2Space TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic10 _ _ _ fact1919 fact1986 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(T25Space TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1987 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic12 _ _ _ fact1936 fact1933 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1990 : ¬(IndiscreteTopology TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1929 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact1991 : ¬(R0Space TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic7 _ _ _ fact1918 fact1990 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(RegularSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1991 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(CompletelyRegularSpace TopologyByExample.ReverseNatExtensionOmegaOne)
    :=
  propLogic38 _ _ _ fact1905 fact1989 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : CompletelyNormalSpace TopologyByExample.ReverseNatExtensionOmegaOne :=
    TopologyByExample.ReverseNatExtensionOmegaOne.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : NormalSpace TopologyByExample.ReverseNatExtensionOmegaOne :=
  propLogic4 _ _ fact1994 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(PerfectlyNormalSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1947 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1929 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1932 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic48 _ _ _ fact1919 fact1933 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TotallyDisconnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1999 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(TotallySeparatedSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic1 _ _ fact1989 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(ZeroDimensionalSpace TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic9 _ _ _ fact1920 fact1990 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(DiscreteTopology TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1927 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1996 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact2004 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : T0Space (sp31) :=
  propLogic26 _ _ fact1905 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(T1Space (sp31)) :=
  have _h4461 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(T2Space (sp31)) :=
  have _h4464 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(T25Space (sp31)) :=
  propLogic1 _ _ fact2008 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic0 _ _ fact2009 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(RegularSpace (sp31)) :=
  have _h4471 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic0 _ _ fact2011 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp31)))

private theorem fact2013 : TopologyByExample.UltraconnectedSpace (sp31) :=
  propLogic26 _ _ fact1918 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : NormalSpace (sp31) :=
  propLogic3 _ _ fact2013 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp31)))

private theorem fact2015 : PreirreducibleSpace (sp31) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact2016 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.ReverseNatExtensionOmegaOne) :=
  propLogic0 _ _ fact1929 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact2017 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp31)) :=
  propLogic23 _ _ fact2016 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic2 _ _ _ fact2015 fact2017 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(PerfectlyNormalSpace (sp31)) :=
  have _h4488 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : PreconnectedSpace (sp31) :=
  propLogic3 _ _ fact2020 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  have _h4495 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : LocallyPathConnectedSpace (sp31) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : LocallyConnectedSpace (sp31) :=
  propLogic3 _ _ fact2023 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  have _h4502 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic223 _ _ _ fact1920 fact1932 («conditional_rule.closed-extension-biconnected-reflection»
    (X := (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic62 _ _ fact2000 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic4 _ _ fact2015 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic1 _ _ fact2007 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TotallyDisconnectedSpace (sp31)) :=
  have _h4513 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TotallySeparatedSpace (sp31)) :=
  have _h4516 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(ZeroDimensionalSpace (sp31)) :=
  have _h4519 : Nonempty TopologyByExample.ReverseNatExtensionOmegaOne := condition1908
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : TopologyByExample.ScatteredSpace (sp31) :=
  propLogic26 _ _ fact1904 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(DiscreteTopology (sp31)) :=
  propLogic0 _ _ fact2032 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic0 _ _ fact2008 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic0 _ _ fact2035 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp31)))

private theorem fact2037 : ¬(CountablyCompactSpace (sp31)) :=
  propLogic23 _ _ fact1980 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.CountablyMetacompactSpace (sp31)) :=
  propLogic7 _ _ _ fact2013 fact2037 (fun _ _ ↦
    «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(CompactSpace (sp31)) :=
  propLogic23 _ _ fact1981 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.ReverseNatExtensionOmegaOne)))

private theorem fact2040 : ¬(TopologyByExample.CountablyParacompactSpace (sp31)) :=
  propLogic39 _ _ _ fact2015 fact2037 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(ParacompactSpace (sp31)) :=
  propLogic1 _ _ fact2040 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic7 _ _ _ Shared03.fact612 Shared03.fact591 (fun _ _ ↦
    «conditional_rule.ultraconnected-dispersion-implies-compact» (X := (Topology.WithUpper ℕᵒᵈ)))

private theorem fact2043 : ¬(Finite (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic1 _ _ Shared03.fact591 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℕᵒᵈ)) :=
  propLogic175 _ _ _ _ fact1773 fact2042 fact2043 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X := (Topology.WithUpper
    ℕᵒᵈ)) (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : T0Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact133 Shared00.fact1012 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : T1Space (sp45) :=
  propLogic138 _ _ _ Shared03.fact411 Shared00.fact1011 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : T2Space (sp45) :=
  propLogic138 _ _ _ Shared03.fact410 Shared00.fact994 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : T25Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact682 Shared00.fact993 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact1007 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(RegularSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact1000 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact1001 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(NormalSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact997 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact998 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact905 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

private theorem condition2055 : Nonempty TopologyByExample.LongLine := by
  have h4566 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h4566

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(PreconnectedSpace (sp45)) :=
  have _h4567 : Nonempty TopologyByExample.LongLine := condition2055
  have _h4568 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h4571 : Nonempty TopologyByExample.LongLine := condition2055
  have _h4572 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.LongLine)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact2057 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(LocallyConnectedSpace (sp45)) :=
  propLogic97 _ _ _ fact15 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic97 _ _ _ fact17 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic97 _ _ _ fact19 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2056 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact908 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact2046 fact2063 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h4589 : Nonempty TopologyByExample.LongLine := condition2055
  have _h4590 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact678 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact680 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact968 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact130 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(DiscreteTopology (sp45)) :=
  propLogic100 _ _ _ Shared02.fact907 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact671 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared03.fact449 Shared00.fact1004
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(CompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(ParacompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : T0Space (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1119 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : T1Space (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1105 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : T2Space (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1104 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : T25Space (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1123 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1007
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(RegularSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1001
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(NormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact997
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact998
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1010
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : PreconnectedSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1094 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 fact131 («conditional_rule.wedge-path-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 fact130 («conditional_rule.wedge-arc-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 fact15
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 fact17
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 fact19
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h4645 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1094 Shared00.fact1002
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact2092 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1013
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1015
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1016
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact990
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(DiscreteTopology (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1005
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1008
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact991
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact118 Shared01.fact1098 Shared00.fact1004
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(CompactSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact118 fact1690 («conditional_rule.wedge-compact» (X :=
    (unitInterval)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(ParacompactSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact118 Shared00.fact1009
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

private theorem fact2106 : TopologyByExample.HasClosedPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

private theorem fact2107 : ¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic47 _ _ fact931 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(T0Space (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2107 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2109 : ¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic1 _ _ fact2107 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(T1Space (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2109 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2111 : WeaklyLocallyCompactSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic14 _ _ fact875 («conditional_rule.closed-extension-weakly-locally-compact» (X :=
    (Topology.WithUpper ℕ)))

private theorem fact2112 : WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)) :=
  propLogic123 _ _ _ _ _ fact623 Shared03.fact413 fact2111 Shared02.fact920
    («conditional_rule.wedge-weakly-locally-compact» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2113 : WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic81 _ _ _ fact931 fact2112
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

private theorem fact2114 : ¬(RegularSpace (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ))) :=
  have _h4694 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (Topology.WithUpper ℕ)))

private theorem fact2115 : ¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic124 _ _ _ _ _ fact623 Shared03.fact413 fact2114 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))) (Y :=
    (TopologyByExample.LongLine)))

private theorem fact2116 : ¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic84 _ _ _ fact931 fact2115 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

private theorem fact2117 : ¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic39 _ _ _ fact2113 fact2116 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(T2Space (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2117 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2119 : ¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic1 _ _ fact2117 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(T25Space (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2119 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2121 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2119 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2121
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(RegularSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2116 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2124 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) :=
  propLogic0 _ _ fact2114 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact2125 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic150 _ _ _ _ _ fact623 Shared03.fact413 fact2124
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2126 : ¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic120 _ _ _ fact931 fact2125 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2126
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2128 : NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic81 _ _ _ fact931 fact940 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : NormalSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2106 Shared03.fact373 fact2128 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2130 : CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic61 _ _ _ fact931 fact942 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : CompletelyNormalSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2106 Shared03.fact373 fact2130 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2132 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) :=
  have _h4730 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (Topology.WithUpper
    ℕ)))

private theorem fact2133 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic124 _ _ _ _ _ fact623 Shared03.fact413 fact2132
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2134 : ¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic84 _ _ _ fact931 fact2133 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2134
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2136 : PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))) :=
  propLogic61 _ _ _ fact931 fact945 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : PreconnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2106 Shared03.fact373 fact2136 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2138 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic81 _ _ _ fact931 fact947 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2106 Shared03.fact373 fact2138 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2140 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic120 _ _ _ fact931 fact949 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2140 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2106 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2106 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2144 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic47 _ _ fact931 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2144
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2146 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic47 _ _ fact931 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2146
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic8 _ _ _ fact2139 fact2147 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp0)))

private theorem fact2149 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic1 _ _ fact2146 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

private theorem fact2150 : ¬(TopologyByExample.UltraconnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2149 («conditional_rule.wedge-ultraconnected»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic141 _ _ _ _ fact2139 fact2143 fact2150 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp0)) (h3 := h3))

private theorem fact2152 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic47 _ _ fact931 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2152
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2154 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2152 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2154
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2156 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic1 _ _ fact2117 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2156
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2158 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic47 _ _ fact931 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2158
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2160 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2107 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2160 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2162 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2158 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(DiscreteTopology (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2162 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2164 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2116 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2164 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2166 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) :=
  propLogic0 _ _ fact2164 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2166
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2168 : CountablyCompactSpace (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ)) :=
  propLogic14 _ _ Shared03.fact1067 («conditional_rule.closed-extension-countably-compact» (X :=
    (Topology.WithUpper ℕ)))

private theorem fact2169 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic4 _ _ fact2168 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact2170 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) :=
  propLogic3 _ _ fact2169 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))))

private theorem fact2171 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)) :=
  propLogic121 _ _ _ _ _ fact623 Shared03.fact413 fact2170 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2172 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic61 _ _ _ fact931 fact2171
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : TopologyByExample.CountablyMetacompactSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2106 Shared03.fact373 fact2172 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2174 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic122 _ _ _ _ _ fact623 Shared03.fact413 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ClosedExtension (Topology.WithUpper
    ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2175 : ¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic120 _ _ _ fact931 fact2174 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(CompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact2106 Shared03.fact373 fact2175 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

private theorem fact2177 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) :=
  propLogic125 _ _ _ _ _ fact623 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedExtension
    (Topology.WithUpper ℕ))) (Y := (TopologyByExample.LongLine)))

private theorem fact2178 : ¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) :=
  propLogic84 _ _ _ fact931 fact2177 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(ParacompactSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2106 Shared03.fact373 fact2178 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : T0Space (sp47) :=
  propLogic105 _ _ Shared00.fact1012 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : T1Space (sp47) :=
  propLogic105 _ _ Shared00.fact1011 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : T2Space (sp47) :=
  propLogic4 _ _ Shared00.fact994 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : T25Space (sp47) :=
  propLogic105 _ _ Shared00.fact993 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic107 _ _ Shared00.fact1007 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.RoyLattice.Space)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13
