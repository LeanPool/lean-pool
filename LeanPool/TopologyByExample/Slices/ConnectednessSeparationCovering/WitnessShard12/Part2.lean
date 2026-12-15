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
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.Pseudocircle
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.RationalSequenceCompactification
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RayExtensionComb
public import LeanPool.TopologyByExample.Spaces.RayExtensionRudinArc
public import LeanPool.TopologyByExample.Spaces.RealExtensions
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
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
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteMetacompactExamples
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
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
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
import LeanPool.TopologyByExample.Theorems.SpecializationPairs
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

private theorem fact1135 : TopologyByExample.HasIsolatedPoint
    TopologyByExample.RationalExtensionPlane :=
  propLogic89 _ _ _ fact751 fact1134 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.RationalExtensionPlane)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(PreconnectedSpace TopologyByExample.RationalExtensionPlane) :=
  propLogic85 _ _ _ _ fact758 fact1135 fact1134 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic8 _ _ _ fact751 fact1132 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RationalExtensionPlane) :=
  propLogic0 _ _ fact1137 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RationalExtensionPlane) :=
  propLogic1 _ _ fact1133 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RationalExtensionPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : T0Space (sp38) :=
  propLogic137 _ _ _ Shared03.fact1152 fact905 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : T1Space (sp38) :=
  propLogic137 _ _ _ Shared03.fact1165 fact910 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : T2Space (sp38) :=
  propLogic137 _ _ _ Shared03.fact1141 fact914 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : T25Space (sp38) :=
  propLogic137 _ _ _ Shared03.fact1173 fact917 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : TopologyByExample.FunctionallyHausdorffSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1153 fact921 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : RegularSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1143 fact924 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : CompletelyRegularSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1144 fact920 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : NormalSpace (sp66) :=
  propLogic30 _ _ _ _ fact908 fact913 («conditional_rule.one-point-compactification-normal» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : NormalSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1157 fact1147 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic93 _ _ _ fact936 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : TotallyDisconnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1168 fact943 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(DiscreteTopology (sp38)) :=
  propLogic68 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(PreconnectedSpace (sp38)) :=
  propLogic38 _ _ _ fact1151 fact1152 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : TopologyByExample.ScatteredSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1151 fact942 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  propLogic176 _ _ _ Shared01.fact567 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  propLogic8 _ _ _ fact1154 fact1155 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact1156 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic8 _ _ _ fact1154 fact1155 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact1161 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1170 fact944 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ZeroDimensionalSpace (sp66) :=
  propLogic126 _ _ _ fact948 fact913
    («conditional_rule.one-point-compactification-zero-dimensional-weakly-locally-compact» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : TotallySeparatedSpace (sp66) :=
  propLogic42 _ _ _ fact1164 fact905 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : TotallySeparatedSpace (sp38) :=
  propLogic137 _ _ _ Shared01.fact570 fact1165 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ZeroDimensionalSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1196 fact1164 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact1149 fact986 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(CompactSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(ParacompactSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : T0Space (sp71) :=
  propLogic138 _ _ _ Shared03.fact533 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(T1Space (sp71)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(T2Space (sp71)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(T25Space (sp71)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(RegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(NormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(PreconnectedSpace (sp71)) :=
  have _h2550 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h2551 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h2554 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h2555 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact1184 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(LocallyConnectedSpace (sp71)) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic97 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact1183 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact1189 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h2570 : Nonempty TopologyByExample.KhalimskyLine := condition346
  have _h2571 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(DiscreteTopology (sp71)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact537 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(CompactSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ParacompactSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact523 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : T0Space (sp73) :=
  propLogic138 _ _ _ Shared02.fact538 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(T1Space (sp73)) :=
  propLogic100 _ _ _ Shared02.fact548 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(T2Space (sp73)) :=
  propLogic100 _ _ _ Shared02.fact550 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(T25Space (sp73)) :=
  propLogic100 _ _ _ Shared02.fact554 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact537 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(RegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact526 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact527 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : NormalSpace (sp73) :=
  propLogic138 _ _ _ Shared02.fact544 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact524 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact546 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(PreconnectedSpace (sp73)) :=
  have _h2616 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h2617 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h2620 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h2621 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.IntegerBroom))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact1214 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(LocallyConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(LocallyPathConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact1219 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h2636 : Nonempty TopologyByExample.IntegerBroom := condition10
  have _h2637 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact552 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact551 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact553 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact555 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact547 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(DiscreteTopology (sp73)) :=
  propLogic100 _ _ _ Shared02.fact535 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact543 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared02.fact523 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared02.fact533 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(CompactSpace (sp73)) :=
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ParacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared02.fact545 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : T0Space (sp70) :=
  propLogic138 _ _ _ Shared01.fact657 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : T1Space (sp70) :=
  propLogic138 _ _ _ Shared02.fact382 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : T2Space (sp70) :=
  propLogic138 _ _ _ Shared02.fact381 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : T25Space (sp70) :=
  propLogic138 _ _ _ Shared00.fact270 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : TopologyByExample.FunctionallyHausdorffSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact254 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : RegularSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact266 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : CompletelyRegularSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact243 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : NormalSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact260 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

private theorem condition1243 : Nonempty TopologyByExample.ContinuumCube := by
  have h2682 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h2682

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(PreconnectedSpace (sp70)) :=
  have _h2683 : Nonempty TopologyByExample.ContinuumCube := condition1243
  have _h2684 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h2687 : Nonempty TopologyByExample.ContinuumCube := condition1243
  have _h2688 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1245 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact1244 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic12 _ _ _ fact1234 fact1251 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h2705 : Nonempty TopologyByExample.ContinuumCube := condition1243
  have _h2706 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(DiscreteTopology (sp70)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact248 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(CompactSpace (sp70)) :=
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ParacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact264 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(T0Space (sp58)) :=
  propLogic93 _ _ _ Shared00.fact842 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(T1Space (sp58)) :=
  propLogic93 _ _ _ Shared00.fact843 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(T2Space (sp58)) :=
  propLogic93 _ _ _ Shared00.fact844 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(T25Space (sp58)) :=
  propLogic93 _ _ _ Shared00.fact848 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact828 («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(RegularSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact841 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact824 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : NormalSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact779 Shared00.fact837 («conditional_rule.sum-normal» (X := (ℚ)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : CompletelyNormalSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact1052 Shared00.fact823 («conditional_rule.sum-completely-normal»
    (X := (ℚ)) (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact840 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1274 : Countable (sp58) :=
  propLogic137 _ _ _ Shared03.fact777 Shared00.fact816 («conditional_rule.sum-countable» (X := (ℚ))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologyByExample.StronglyConnectedSpace ℚ) :=
  propLogic66 _ _ _ Shared03.fact1057 Shared03.fact1058 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  propLogic176 _ _ _ fact1275 («conditional_rule.sum-strongly-connected-summands» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(PreconnectedSpace (sp58)) :=
  propLogic8 _ _ _ fact1274 fact1276 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  propLogic1 _ _ fact1277 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(DiscreteTopology (sp58)) :=
  propLogic93 _ _ _ Shared00.fact817 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1280 : ¬(Subsingleton (sp58)) :=
  propLogic1 _ _ fact1279 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic12 _ _ _ fact1274 fact1280 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(LocallyConnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact833 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1285 : ¬(TopologyByExample.CompactOpenHomeoGroup ℚ) :=
    TopologyByExample.HomeoGroups.rat_not_compactOpenHomeoGroup

private theorem fact1286 : ¬(Finite ℚ) :=
  propLogic1 _ _ fact1285 (fun _ ↦ «conditional_rule.finite-implies-compact-open-homeo-group» (X :=
    (ℚ)))

private theorem fact1287 : ¬(Finite (sp58)) :=
  propLogic68 _ _ _ fact1286 («conditional_rule.sum-finite» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic196 _ _ _ fact1264 fact1287 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp58)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact1288 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact846 («conditional_rule.sum-totally-path-disconnected» (X := (ℚ))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact845 («conditional_rule.sum-totally-disconnected» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact847 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact849 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1294 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))) :=
  propLogic23 _ _ Shared03.fact599 («conditional_rule.open-extension-scattered» (X := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic93 _ _ _ fact1294 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact836 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic93 _ _ _ Shared00.fact820 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact1054 Shared00.fact827
    («conditional_rule.sum-countably-metacompact» (X := (ℚ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(CompactSpace (sp58)) :=
  propLogic68 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ParacompactSpace (sp58) :=
  propLogic137 _ _ _ Shared03.fact778 Shared00.fact838 («conditional_rule.sum-paracompact» (X :=
    (ℚ)) (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : T0Space ((ℚ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared03.fact784 Shared01.fact1003 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(T1Space ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(T2Space ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(T25Space ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(RegularSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(CompletelyRegularSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : NormalSpace ((ℚ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared03.fact779 Shared01.fact1021 («conditional_rule.sum-normal» (X := (ℚ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : CompletelyNormalSpace ((ℚ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared03.fact1052 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(PerfectlyNormalSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (Prop)))

private theorem condition1311 : Nonempty Prop := by
  have h2822 : Nonempty Prop := inferInstance
  exact h2822

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(PreconnectedSpace ((ℚ) ⊕ (Prop))) :=
  have _h2821 : Nonempty ℚ := condition706
  have _h2823 : Nonempty Prop := condition1311
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕ (Prop))) :=
  have _h2826 : Nonempty ℚ := condition706
  have _h2827 : Nonempty Prop := condition1311
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic0 _ _ fact1313 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((ℚ) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(LocallyConnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(LocallyPathConnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic0 _ _ fact1312 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := ((ℚ) ⊕
    (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕ (Prop))) :=
  propLogic1 _ _ fact1318 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    ((ℚ) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕ (Prop))) :=
  have _h2842 : Nonempty ℚ := condition706
  have _h2843 : Nonempty Prop := condition1311
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1036 («conditional_rule.sum-totally-path-disconnected» (X := (ℚ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(TotallyDisconnectedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1035 («conditional_rule.sum-totally-disconnected» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(TotallySeparatedSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1037 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(ZeroDimensionalSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1039 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(DiscreteTopology ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact789 («conditional_rule.sum-discrete» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1013 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact1050 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared03.fact1054 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(CompactSpace ((ℚ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ParacompactSpace ((ℚ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared03.fact778 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (ℚ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : T0Space (sp64) :=
  propLogic138 _ _ _ Shared03.fact941 Shared03.fact784 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : T1Space (sp64) :=
  propLogic138 _ _ _ Shared00.fact657 Shared03.fact760 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : T2Space (sp64) :=
  propLogic138 _ _ _ Shared01.fact890 Shared03.fact759 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : T25Space (sp64) :=
  propLogic138 _ _ _ Shared00.fact666 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : TopologyByExample.FunctionallyHausdorffSpace (sp64) :=
  propLogic138 _ _ _ Shared00.fact636 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : RegularSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact506 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : CompletelyRegularSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact488 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : NormalSpace (sp64) :=
  propLogic138 _ _ _ Shared03.fact468 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : CompletelyNormalSpace (sp64) :=
  propLogic138 _ _ _ Shared03.fact429 Shared03.fact1052 («conditional_rule.sum-completely-normal»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(PreconnectedSpace (sp64)) :=
  have _h2888 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h2889 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h2892 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h2893 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1343 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(LocallyConnectedSpace (sp64)) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact1342 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic12 _ _ _ fact1333 fact1349 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h2910 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h2911 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(DiscreteTopology (sp64)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic138 _ _ _ Shared03.fact445 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(CompactSpace (sp64)) :=
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ParacompactSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact504 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(T0Space (sp67)) :=
  propLogic47 _ _ Shared03.fact775 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(T1Space (sp67)) :=
  propLogic1 _ _ fact1362 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(T2Space (sp67)) :=
  propLogic1 _ _ fact1363 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(T25Space (sp67)) :=
  propLogic1 _ _ fact1364 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic0 _ _ fact1365 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : RegularSpace (sp67) :=
  propLogic45 _ _ _ Shared03.fact775 Shared03.fact780
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : CompletelyRegularSpace (sp67) :=
  propLogic43 _ _ _ Shared03.fact775 Shared03.fact782
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : NormalSpace (sp67) :=
  propLogic45 _ _ _ Shared03.fact775 Shared03.fact779
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : CompletelyNormalSpace (sp67) :=
  propLogic43 _ _ _ Shared03.fact775 Shared03.fact1052
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : PerfectlyNormalSpace (sp67) :=
  propLogic45 _ _ _ Shared03.fact775 Shared03.fact1051
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(PreconnectedSpace ℚ) :=
  propLogic8 _ _ _ Shared03.fact777 fact1275 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(PreconnectedSpace (sp67)) :=
  propLogic44 _ _ _ Shared03.fact775 fact1372 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.ArcConnectedSpace ℚ) :=
  propLogic12 _ _ _ Shared03.fact777 Shared03.fact1058 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologyByExample.PathPreconnectedSpace ℚ) :=
  propLogic7 _ _ _ Shared03.fact759 fact1374 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared03.fact775 fact1375
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic44 _ _ _ Shared03.fact775 fact1374
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(LocallyConnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared03.fact775 Shared03.fact794
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic46 _ _ _ Shared03.fact775 Shared03.fact791
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic47 _ _ Shared03.fact775
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic24 _ _ Shared03.fact775 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact1381 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  propLogic47 _ _ Shared03.fact775
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic47 _ _ Shared03.fact775
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic0 _ _ fact1384 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic1 _ _ fact1385 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic47 _ _ Shared03.fact775 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic0 _ _ fact1362 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp67)))

private theorem fact1389 : ¬(WeaklyLocallyCompactSpace (sp67)) :=
  propLogic46 _ _ _ Shared03.fact775 Shared03.fact761
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(DiscreteTopology (sp67)) :=
  propLogic0 _ _ fact1389 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic0 _ _ fact1364 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic0 _ _ fact1391 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic43 _ _ _ Shared03.fact775 Shared03.fact1054
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(CompactSpace (sp67)) :=
  propLogic44 _ _ _ Shared03.fact775 Shared03.fact770
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ParacompactSpace (sp67) :=
  propLogic45 _ _ _ Shared03.fact775 Shared03.fact778
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : T0Space (sp35) :=
  propLogic138 _ _ _ Shared02.fact122 Shared03.fact1029 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(T1Space (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(T2Space (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(T25Space (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(RegularSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : NormalSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact109 Shared03.fact1037 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem condition1406 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h3022 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h3022

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1407 : Nonempty TopologyByExample.PosetTwoZeros := by
  have h3024 : Nonempty TopologyByExample.PosetTwoZeros := inferInstance
  exact h3024

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(PreconnectedSpace (sp35)) :=
  have _h3023 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1406
  have _h3025 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h3028 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1406
  have _h3029 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact1409 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : LocallyConnectedSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact123 Shared03.fact1035 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact1408 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic8 _ _ _ fact1411 fact1409 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h3044 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1406
  have _h3045 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(DiscreteTopology (sp35)) :=
  propLogic100 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic97 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact115 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(CompactSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ParacompactSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact107 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1428 : TopologyByExample.HasClosedPoint (sp12) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(T0Space (sp1)) :=
  propLogic47 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(T1Space (sp1)) :=
  propLogic1 _ _ fact1429 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(T2Space (sp1)) :=
  propLogic1 _ _ fact1430 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(T25Space (sp1)) :=
  propLogic1 _ _ fact1431 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic0 _ _ fact1432 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(RegularSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(RegularSpace (sp1)) :=
  propLogic84 _ _ _ fact1428 fact1434 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic120 _ _ _ fact1428 fact1436
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : NormalSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact109 Shared03.fact1037
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : NormalSpace (sp1) :=
  propLogic81 _ _ _ fact1428 fact1438 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic120 _ _ _ fact1428 fact1440 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic84 _ _ _ fact1428 fact1442 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : PreconnectedSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact113 Shared03.fact1022
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : PreconnectedSpace (sp1) :=
  propLogic61 _ _ _ fact1428 fact1444 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.PathPreconnectedSpace (sp1)) :=
  propLogic84 _ _ _ fact1428 fact1446 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic120 _ _ _ fact1428 fact1448 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : LocallyConnectedSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact123 Shared03.fact1035
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : LocallyConnectedSpace (sp1) :=
  propLogic81 _ _ _ fact1428 fact1450 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic84 _ _ _ fact1428 fact1452
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic47 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic24 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact1455 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic47 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic47 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic0 _ _ fact1458 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic1 _ _ fact1459 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic47 _ _ fact1428 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic0 _ _ fact1429 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp1)))

private theorem fact1463 : ¬(WeaklyLocallyCompactSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact134
    («conditional_rule.wedge-weakly-locally-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact1464 : ¬(WeaklyLocallyCompactSpace (sp1)) :=
  propLogic84 _ _ _ fact1428 fact1463
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(DiscreteTopology (sp1)) :=
  propLogic0 _ _ fact1464 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic0 _ _ fact1435 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic8 _ _ _ fact1451 fact1453 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact115 Shared03.fact1025
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic61 _ _ _ fact1428 fact1468
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(CompactSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(CompactSpace (sp1)) :=
  propLogic120 _ _ _ fact1428 fact1470 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ParacompactSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact107 Shared03.fact1038
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ParacompactSpace (sp1) :=
  propLogic81 _ _ _ fact1428 fact1472 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : T0Space (sp12) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact122 Shared03.fact1029
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(T1Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(T2Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(T25Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic8 _ _ _ fact1450 fact1480 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic8 _ _ _ fact1450 fact1446 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(DiscreteTopology (sp12)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared03.fact1014
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared03.fact1031 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : T0Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact81 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(T1Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact841
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(T2Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact842
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(T25Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact846
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact817
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(RegularSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact835
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact812
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : NormalSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact216 Shared02.fact831
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact811
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact834
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : PreconnectedSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact182 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact181 Shared02.fact833
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact802
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : LocallyConnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact207 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact829
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact825
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic8 _ _ _ fact1502 fact1507 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic8 _ _ _ fact1504 fact1505 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact844
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact843
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact845
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact847
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact837
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(DiscreteTopology (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact816
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact830
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared02.fact804
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact188 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(CompactSpace (sp19)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ParacompactSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact818 Shared01.fact221 Shared02.fact832
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : T0Space (sp14) :=
  propLogic105 _ _ fact1396 («conditional_rule.uniform-cone-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(T1Space (sp14)) :=
  propLogic107 _ _ fact1397 («conditional_rule.uniform-cone-t1» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(T2Space (sp14)) :=
  propLogic32 _ _ fact1398 («conditional_rule.uniform-cone-t2-reflection» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(T25Space (sp14)) :=
  propLogic107 _ _ fact1399 («conditional_rule.uniform-cone-urysohn» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic107 _ _ fact1400 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(RegularSpace (sp14)) :=
  propLogic32 _ _ fact1401 («conditional_rule.uniform-cone-regular-reflection» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic107 _ _ fact1402 («conditional_rule.uniform-cone-completely-regular» (X := (sp35)))

private theorem fact1528 : TopologyByExample.CountablyParacompactSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact114 Shared03.fact1024
    («conditional_rule.sum-countably-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : NormalSpace (sp14) :=
  propLogic80 _ _ _ fact1403 fact1528 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic32 _ _ fact1404 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic13 _ _ fact1405 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : PreconnectedSpace (sp14) :=
  propLogic3 _ _ fact1532 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : TopologyByExample.ArcConnectedSpace (sp14) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : LocallyConnectedSpace (sp14) :=
  propLogic4 _ _ fact1411 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic32 _ _ fact1412 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic0 _ _ fact1536 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp14)))

private theorem condition1538 : Nonempty (sp35) := by
  have h3291 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1406
  let : Nonempty TopologyByExample.BernsteinPlane.carrier := h3291
  have h3290 : Nonempty (sp35) := inferInstance
  exact h3290

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h3292 : Nonempty (sp35) := condition1538
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact1539 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  have _h3297 : Nonempty (sp35) := condition1538
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic1 _ _ fact1522 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic1 _ _ fact1522 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic1 _ _ fact1523 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(ZeroDimensionalSpace (sp14)) :=
  have _h3306 : Nonempty (sp35) := condition1538
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  have _h3309 : Nonempty (sp35) := condition1538
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic32 _ _ fact1423 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(DiscreteTopology (sp14)) :=
  propLogic0 _ _ fact1547 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic32 _ _ fact1424 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic105 _ _ fact1425 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(CompactSpace (sp14)) :=
  propLogic32 _ _ fact1426 («conditional_rule.uniform-cone-compact-reflection» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ParacompactSpace (sp14) :=
  propLogic14 _ _ fact1427 («conditional_rule.uniform-cone-paracompact» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(T0Space (sp28)) :=
  propLogic47 _ _ Shared01.fact886 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(T1Space (sp28)) :=
  propLogic1 _ _ fact1553 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(T2Space (sp28)) :=
  propLogic1 _ _ fact1554 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(T25Space (sp28)) :=
  propLogic1 _ _ fact1555 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic0 _ _ fact1556 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : RegularSpace (sp28) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact895
    («conditional_rule.indiscrete-loop-blowup-regular» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : CompletelyRegularSpace (sp28) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact883
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : NormalSpace (sp28) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact892
    («conditional_rule.indiscrete-loop-blowup-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic120 _ _ _ Shared01.fact886 Shared01.fact882
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic84 _ _ _ Shared01.fact886 Shared01.fact894
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : PreconnectedSpace (sp28) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact884
    («conditional_rule.indiscrete-loop-blowup-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact893
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : TopologyByExample.ArcConnectedSpace (sp28) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact878
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : LocallyConnectedSpace (sp28) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact887
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic84 _ _ _ Shared01.fact886 Shared01.fact888
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic24 _ _ Shared01.fact886 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact1569 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic0 _ _ fact1572 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic1 _ _ fact1573 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic47 _ _ Shared01.fact886 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic0 _ _ fact1553 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(DiscreteTopology (sp28)) :=
  propLogic0 _ _ fact1575 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic0 _ _ fact1562 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic8 _ _ _ fact1566 fact1567 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact885
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(CompactSpace (sp28)) :=
  propLogic120 _ _ _ Shared01.fact886 Shared01.fact880
    («conditional_rule.indiscrete-loop-blowup-compact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ParacompactSpace (sp28) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact889
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(T0Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(T1Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(T2Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(T25Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(RegularSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : NormalSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact220 Shared03.fact1037 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(PreconnectedSpace (sp59)) :=
  have _h3404 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h3405 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h3408 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h3409 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1594 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : LocallyConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact209 Shared03.fact1035 («conditional_rule.sum-locally-connected»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : LocallyPathConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact210 Shared03.fact1036
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1593 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

private theorem fact1600 : ¬(TopologyByExample.HasCountableDispersionSet (sp59)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1600 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h3426 : Nonempty (ℝ × WithTopology Bool ⊤) := condition416
  have _h3427 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(DiscreteTopology (sp59)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact190 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(CompactSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ParacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact222 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : T0Space (sp72) :=
  propLogic138 _ _ _ Shared03.fact1029 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(T1Space (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(T2Space (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(T25Space (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(RegularSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(CompletelyRegularSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : NormalSpace (sp72) :=
  propLogic138 _ _ _ Shared03.fact1037 Shared01.fact216 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(CompletelyNormalSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(PreconnectedSpace (sp72)) :=
  have _h3472 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h3473 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h3476 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h3477 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact1625 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : LocallyConnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared03.fact1035 Shared01.fact207 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : LocallyPathConnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared03.fact1036 Shared01.fact206
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact1624 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic8 _ _ _ fact1627 fact1625 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h3492 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h3493 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic97 _ _ _ Shared01.fact79 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(DiscreteTopology (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic100 _ _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic138 _ _ _ Shared03.fact1025 Shared01.fact188
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(CompactSpace (sp72)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ParacompactSpace (sp72) :=
  propLogic138 _ _ _ Shared03.fact1038 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

private theorem fact1644 : TopologyByExample.HasClosedPoint (sp46) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(T0Space (sp46)) :=
  propLogic47 _ _ Shared03.fact1031 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(T0Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1645 («conditional_rule.wedge-t0» (X := (ℝ))
    (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(T1Space (sp46)) :=
  propLogic1 _ _ fact1645 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(T1Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1647 («conditional_rule.wedge-t1» (X := (ℝ))
    (Y := (sp46)))

private theorem fact1649 : WeaklyLocallyCompactSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1047
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(RegularSpace (sp46)) :=
  propLogic46 _ _ _ Shared03.fact1031 Shared03.fact1018
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(T2Space (sp46)) :=
  propLogic39 _ _ _ fact1649 fact1650 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(T2Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1651 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(T25Space (sp46)) :=
  propLogic1 _ _ fact1651 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(T25Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1653 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic0 _ _ fact1653 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1655
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(RegularSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1650 («conditional_rule.wedge-regular» (X :=
    (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic44 _ _ _ Shared03.fact1031 Shared03.fact1019
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1658
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : NormalSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1037
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : NormalSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact216 fact1660
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic44 _ _ _ Shared03.fact1031 Shared03.fact1012
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1662
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic46 _ _ _ Shared03.fact1031 Shared03.fact1013
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1664
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : PreconnectedSpace (sp46) :=
  propLogic43 _ _ _ Shared03.fact1031 Shared03.fact1022
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : PreconnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact182 fact1666
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : TopologyByExample.PathPreconnectedSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1040
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact181 fact1668
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic44 _ _ _ Shared03.fact1031 Shared03.fact1009
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1670 («conditional_rule.wedge-arc-connected»
    (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : LocallyConnectedSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1035
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : LocallyConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact207 fact1672
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : LocallyPathConnectedSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1036
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : LocallyPathConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact206 fact1674
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic47 _ _ Shared03.fact1031
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1676
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic196 _ _ _ fact1646 fact1663 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp11)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic47 _ _ Shared03.fact1031
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1679
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic8 _ _ _ fact1673 fact1680 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic47 _ _ Shared03.fact1031
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1682
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1682 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1684
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic1 _ _ fact1651 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1686
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic47 _ _ Shared03.fact1031 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1688
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic0 _ _ fact1645 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1690 («conditional_rule.wedge-scattered» (X
    := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact1688 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(DiscreteTopology (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1692 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic0 _ _ fact1650 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1644 fact1694 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact1694 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1644 fact1696
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic43 _ _ _ Shared03.fact1031 Shared03.fact1025
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact188 fact1698
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(CompactSpace (sp11)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ParacompactSpace (sp46) :=
  propLogic45 _ _ _ Shared03.fact1031 Shared03.fact1038
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ParacompactSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1644 Shared01.fact221 fact1701
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : T0Space (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1029 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(T1Space (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(T2Space (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(T25Space (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(RegularSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : NormalSpace (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1037 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : PreconnectedSpace (sp45) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1022 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : TopologyByExample.PathPreconnectedSpace (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1040 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : LocallyConnectedSpace (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1035 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : LocallyPathConnectedSpace (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1036 Shared01.fact206
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1034
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic8 _ _ _ fact1714 fact1719 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic8 _ _ _ fact1716 fact1719 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1043
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1045
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1048
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared01.fact79
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(DiscreteTopology (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1027
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1014
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1015
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1025 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(CompactSpace (sp45)) :=
  propLogic71 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ParacompactSpace (sp45) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 Shared01.fact68 Shared03.fact1038 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(T0Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact842
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(T1Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact843
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(T2Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact844
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(T25Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact848
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact828
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(RegularSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact841
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact824
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : NormalSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact216 Shared00.fact837
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : CompletelyNormalSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact178 Shared00.fact823
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact840
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : PreconnectedSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact182 Shared00.fact825
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact181 Shared00.fact839
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact819
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : LocallyConnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact207 Shared00.fact834
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : LocallyPathConnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact206 Shared00.fact835
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact833
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic8 _ _ _ fact1744 fact1749 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic8 _ _ _ fact1746 fact1749 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact846
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact845
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact847
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact849
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 fact1294
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(DiscreteTopology (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact817
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact836
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared00.fact820
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact188 Shared00.fact827
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(CompactSpace (sp27)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ParacompactSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact829 Shared01.fact221 Shared00.fact838
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(T0Space (sp69)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(T1Space (sp69)) :=
  propLogic1 _ _ fact1763 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact181
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic24 _ _ Shared01.fact68 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(T2Space (sp69)) :=
  propLogic10 _ _ _ fact1765 fact1766 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(T25Space (sp69)) :=
  propLogic1 _ _ fact1767 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic0 _ _ fact1768 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : RegularSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared03.fact820
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : CompletelyRegularSpace (sp69) :=
  propLogic43 _ _ _ Shared01.fact68 Shared03.fact819
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : NormalSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact216
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : CompletelyNormalSpace (sp69) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact178
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : PerfectlyNormalSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact218
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : PreconnectedSpace (sp69) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact182
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : LocallyConnectedSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact207
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : LocallyPathConnectedSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact206
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared01.fact68
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic24 _ _ Shared01.fact68 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact1779 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected»
    (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic47 _ _ Shared01.fact68
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic0 _ _ fact1782 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact1767 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic0 _ _ fact1763 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact1785 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic0 _ _ fact1767 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic0 _ _ fact1788 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact188
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(CompactSpace (sp69)) :=
  propLogic44 _ _ _ Shared01.fact68 Shared01.fact37
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ParacompactSpace (sp69) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact221
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(T0Space (sp68)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(T1Space (sp68)) :=
  propLogic1 _ _ fact1793 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : LocallyPathConnectedSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact206
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic47 _ _ Shared01.fact68
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(T2Space (sp68)) :=
  propLogic10 _ _ _ fact1795 fact1796 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(T25Space (sp68)) :=
  propLogic1 _ _ fact1797 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  propLogic0 _ _ fact1798 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : RegularSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared03.fact820
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : CompletelyRegularSpace (sp68) :=
  propLogic43 _ _ _ Shared01.fact68 Shared03.fact819
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : NormalSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact216
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : CompletelyNormalSpace (sp68) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact178
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : PerfectlyNormalSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact218
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : PreconnectedSpace (sp68) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact182
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact181
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : TopologyByExample.ArcConnectedSpace (sp68) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact78
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : LocallyConnectedSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact207
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic24 _ _ Shared01.fact68 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1809 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic47 _ _ Shared01.fact68
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic0 _ _ fact1812 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic1 _ _ fact1797 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic47 _ _ Shared01.fact68 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic0 _ _ fact1793 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(DiscreteTopology (sp68)) :=
  propLogic0 _ _ fact1815 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic0 _ _ fact1797 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic0 _ _ fact1818 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic43 _ _ _ Shared01.fact68 Shared01.fact188
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(CompactSpace (sp68)) :=
  propLogic44 _ _ _ Shared01.fact68 Shared01.fact37
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ParacompactSpace (sp68) :=
  propLogic45 _ _ _ Shared01.fact68 Shared01.fact221
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : T0Space (sp65) :=
  propLogic138 _ _ _ Shared01.fact755 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(T1Space (sp65)) :=
  propLogic100 _ _ _ Shared01.fact764 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(T2Space (sp65)) :=
  propLogic100 _ _ _ Shared01.fact765 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(T25Space (sp65)) :=
  propLogic100 _ _ _ Shared01.fact769 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact754 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(RegularSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact738 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact745 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(NormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact761 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact744 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact763 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1833 : Nonempty TopologyByExample.OverlappingInterval := by
  have h3896 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h3896

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(PreconnectedSpace (sp65)) :=
  have _h3897 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h3898 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h3901 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h3902 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1835 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : LocallyConnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared01.fact759 Shared01.fact207 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : LocallyPathConnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared01.fact760 Shared01.fact206
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : TopologyByExample.LocallyArcConnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared01.fact730 Shared00.fact954
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1834 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic8 _ _ _ fact1837 fact1835 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h3917 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h3918 : Nonempty ℝ := condition414
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact767 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact766 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact768 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact770 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact733 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(DiscreteTopology (sp65)) :=
  propLogic100 _ _ _ Shared01.fact734 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact739 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic100 _ _ _ Shared01.fact740 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic138 _ _ _ Shared01.fact750 Shared01.fact188
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(CompactSpace (sp65)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ParacompactSpace (sp65) :=
  propLogic138 _ _ _ Shared01.fact762 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : T0Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact755 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(T1Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(T2Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact765
    («conditional_rule.wedge-t2» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(T25Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(RegularSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(NormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact761
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : PreconnectedSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact747 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact746 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : TopologyByExample.ArcConnectedSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact729 Shared01.fact78
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : LocallyConnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact759 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : LocallyPathConnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact760 Shared01.fact206
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : TopologyByExample.LocallyArcConnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact730 Shared00.fact954
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic8 _ _ _ fact1865 fact1870 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic8 _ _ _ fact1867 fact1870 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(DiscreteTopology (sp36)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact750 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(CompactSpace (sp36)) :=
  propLogic71 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OverlappingInterval)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ParacompactSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 Shared01.fact68 Shared01.fact762 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(T0Space (sp44)) :=
  propLogic97 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(T1Space (sp44)) :=
  propLogic97 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(T2Space (sp44)) :=
  propLogic97 _ _ _ Shared03.fact712 («conditional_rule.sum-t2» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(T25Space (sp44)) :=
  propLogic97 _ _ _ Shared03.fact716 («conditional_rule.sum-urysohn» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact692 («conditional_rule.sum-functionally-hausdorff» (X := (sp66))
    (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : RegularSpace (sp44) :=
  propLogic138 _ _ _ fact924 Shared03.fact705 («conditional_rule.sum-regular» (X := (sp66)) (Y :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : CompletelyRegularSpace (sp44) :=
  propLogic138 _ _ _ fact920 Shared03.fact682 («conditional_rule.sum-completely-regular» (X :=
    (sp66)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : NormalSpace (sp44) :=
  propLogic138 _ _ _ fact1147 Shared03.fact697 («conditional_rule.sum-normal» (X := (sp66)) (Y :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic100 _ _ _ fact936 («conditional_rule.sum-completely-normal» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic100 _ _ _ fact965 («conditional_rule.sum-perfectly-normal» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ZeroDimensionalSpace (sp44) :=
  propLogic138 _ _ _ fact1164 Shared03.fact717 («conditional_rule.sum-zero-dimensional» (X :=
    (sp66)) (Y := (ℕ × WithTopology Bool ⊤)))

private theorem fact1895 : ¬(IndiscreteTopology (sp44)) :=
  propLogic0 _ _ fact1893 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(PreconnectedSpace (sp44)) :=
  propLogic38 _ _ _ fact1894 fact1895 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  propLogic1 _ _ fact1896 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1897 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic100 _ _ _ fact952 («conditional_rule.sum-locally-connected» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

private theorem fact1900 : ¬(LocallyPathConnectedSpace TopologyByExample.RationalSequence) :=
  propLogic1 _ _ fact951 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic28 _ _ fact1900 («conditional_rule.one-point-compactification-locally-path-connected» (X
    := (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic100 _ _ _ fact1901 («conditional_rule.sum-locally-path-connected» (X := (sp66)) (Y := (ℕ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact693 («conditional_rule.sum-locally-arc-connected» (X := (sp66)) (Y
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic196 _ _ _ fact1884 fact1892 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp44)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1904 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic170 _ _ _ Shared03.fact708 («conditional_rule.sum-strongly-connected-summands» (X :=
    (sp66)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact714 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp66)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact713 («conditional_rule.sum-totally-disconnected» (X := (sp66)) (Y
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact715 («conditional_rule.sum-totally-separated» (X := (sp66)) (Y :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact706 («conditional_rule.sum-scattered» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(DiscreteTopology (sp44)) :=
  propLogic97 _ _ _ Shared03.fact691 («conditional_rule.sum-discrete» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact694 («conditional_rule.sum-metrizable» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact674 («conditional_rule.sum-completely-metrizable» (X := (sp66)) (Y
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic138 _ _ _ fact986 Shared03.fact690 («conditional_rule.sum-countably-metacompact» (X :=
    (sp66)) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(CompactSpace (sp44)) :=
  propLogic97 _ _ _ Shared03.fact673 («conditional_rule.sum-compact» (X := (sp66)) (Y := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ParacompactSpace (sp66) :=
  propLogic4 _ _ fact929 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ParacompactSpace (sp44) :=
  propLogic138 _ _ _ fact1916 Shared03.fact700 («conditional_rule.sum-paracompact» (X := (sp66)) (Y
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : T0Space (sp43) :=
  propLogic137 _ _ _ Shared02.fact37 fact905 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : T1Space (sp43) :=
  propLogic137 _ _ _ Shared02.fact2 fact910 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : T2Space (sp43) :=
  propLogic137 _ _ _ Shared02.fact1 fact914 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : T25Space (sp43) :=
  propLogic137 _ _ _ Shared02.fact39 fact917 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : TopologyByExample.FunctionallyHausdorffSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact28 fact921 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : RegularSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact35 fact924 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : CompletelyRegularSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact21 fact920 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : NormalSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact16 fact1147 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic93 _ _ _ fact936 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic93 _ _ _ fact965 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : TotallyDisconnectedSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact19 fact943 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(DiscreteTopology (sp43)) :=
  propLogic68 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(PreconnectedSpace (sp43)) :=
  propLogic38 _ _ _ fact1928 fact1929 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : TopologyByExample.ScatteredSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact30 fact942 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic176 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  propLogic8 _ _ _ fact1931 fact1932 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1933 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic8 _ _ _ fact1931 fact1932 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ParacompactSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact34 fact1916 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(CompactSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic174 _ _ _ _ fact1939 fact1931 fact1940 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : TopologyByExample.TotallyPathDisconnectedSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact38 fact944 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : TotallySeparatedSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact0 fact1165 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ZeroDimensionalSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact20 fact1164 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic68 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic137 _ _ _ Shared02.fact24 fact986 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Appert)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : T0Space ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1119 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : T1Space ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1105 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : T2Space ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1104 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : T25Space ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1123 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1103 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : RegularSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1091 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : CompletelyRegularSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1092 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : NormalSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1111 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : CompletelyNormalSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1090 Shared03.fact1052 («conditional_rule.sum-completely-normal»
    (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : PerfectlyNormalSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1096 Shared03.fact1051 («conditional_rule.sum-perfectly-normal»
    (X := (unitInterval)) (Y := (ℚ)))

private theorem condition1958 : Nonempty unitInterval := by
  have h4151 : Nonempty unitInterval := inferInstance
  exact h4151

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(PreconnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  have _h4152 : Nonempty unitInterval := condition1958
  have _h4153 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  have _h4156 : Nonempty unitInterval := condition1958
  have _h4157 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic0 _ _ fact1960 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((unitInterval) ⊕ (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(LocallyConnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(LocallyPathConnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic0 _ _ fact1959 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    ((unitInterval) ⊕ (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (ℚ))) :=
  propLogic100 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕ (ℚ))) :=
  propLogic12 _ _ _ fact1949 fact1966 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := ((unitInterval)
    ⊕ (ℚ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  have _h4174 : Nonempty unitInterval := condition1958
  have _h4175 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TotallyDisconnectedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic100 _ _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TotallySeparatedSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic100 _ _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(ZeroDimensionalSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic100 _ _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(DiscreteTopology ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact789 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : TopologicalSpace.MetrizableSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1086 Shared03.fact758 («conditional_rule.sum-metrizable» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact1050 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1098 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(CompactSpace ((unitInterval) ⊕ (ℚ))) :=
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ParacompactSpace ((unitInterval) ⊕ (ℚ)) :=
  propLogic138 _ _ _ Shared01.fact1112 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : T0Space (sp76) :=
  propLogic64 _ _ Shared03.fact784 («conditional_rule.uniform-cone-t0» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : T1Space (sp76) :=
  propLogic64 _ _ Shared03.fact760 («conditional_rule.uniform-cone-t1» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : T2Space (sp76) :=
  propLogic3 _ _ Shared03.fact759 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : T25Space (sp76) :=
  propLogic64 _ _ Shared03.fact1060 («conditional_rule.uniform-cone-urysohn» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : TopologyByExample.FunctionallyHausdorffSpace (sp76) :=
  propLogic64 _ _ Shared03.fact1057 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : RegularSpace (sp76) :=
  propLogic3 _ _ Shared03.fact780 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : CompletelyRegularSpace (sp76) :=
  propLogic64 _ _ Shared03.fact782 («conditional_rule.uniform-cone-completely-regular» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : NormalSpace (sp76) :=
  propLogic126 _ _ _ Shared03.fact779 Shared03.fact1053
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : PerfectlyNormalSpace (sp76) :=
  propLogic26 _ _ Shared03.fact1051 («conditional_rule.uniform-cone-perfectly-normal» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : CompletelyNormalSpace (sp76) :=
  propLogic3 _ _ fact1987 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : TopologyByExample.PathPreconnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : PreconnectedSpace (sp76) :=
  propLogic3 _ _ fact1989 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : TopologyByExample.ArcConnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(LocallyConnectedSpace (sp76)) :=
  propLogic28 _ _ Shared03.fact794 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(LocallyPathConnectedSpace (sp76)) :=
  propLogic28 _ _ Shared03.fact791
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact1993 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  have _h4230 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic1 _ _ fact1995 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h4235 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (ℚ)))

private theorem fact1998 : ¬(Subsingleton (sp76)) :=
  propLogic1 _ _ fact1995 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic48 _ _ _ fact1989 fact1998 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp76)))

private theorem fact2000 : SigmaCompactSpace ℚ :=
  propLogic4 _ _ Shared03.fact777 (fun _ ↦ «conditional_rule.countable-implies-sigma-compact» (X :=
    (ℚ)))

private theorem fact2001 : SigmaCompactSpace (sp76) :=
  propLogic26 _ _ fact2000 («conditional_rule.uniform-cone-sigma-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(ZeroDimensionalSpace (sp76)) :=
  have _h4247 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic252 _ _ _ _ _ fact1986 fact1981 fact2001 fact2002 (fun _ _ _ _ ↦
    «conditional_rule.normal-hausdorff-sigma-compact-totally-disconnected-implies-zero-dimensional»
    (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic1 _ _ fact2003 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  have _h4253 : Nonempty ℚ := condition706
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (ℚ)))

private theorem fact2006 : ¬(WeaklyLocallyCompactSpace (sp76)) :=
  propLogic107 _ _ Shared03.fact770 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(DiscreteTopology (sp76)) :=
  propLogic0 _ _ fact2006 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp76)))

private theorem fact2008 : SecondCountableTopology ℚ :=
  propLogic41 _ _ _ Shared03.fact777 Shared03.fact1055 (fun _ _ ↦
    «conditional_rule.countable-first-countable-implies-second-countable» (X := (ℚ)))

private theorem fact2009 : SecondCountableTopology (sp76) :=
  propLogic3 _ _ fact2008 (fun _ ↦ «conditional_rule.uniform-cone-second-countable» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : TopologicalSpace.MetrizableSpace (sp76) :=
  propLogic177 _ _ _ _ fact1984 fact1981 fact2009 (fun _ _ _ ↦
    «conditional_rule.regular-t2-second-countable-implies-metrizable» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic28 _ _ Shared03.fact1050
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic64 _ _ Shared03.fact1054 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(CompactSpace (sp76)) :=
  propLogic28 _ _ Shared03.fact770 («conditional_rule.uniform-cone-compact-reflection» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ParacompactSpace (sp76) :=
  propLogic26 _ _ Shared03.fact778 («conditional_rule.uniform-cone-paracompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ParacompactSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact820 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : NormalSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic5 _ _ _ fact2015 fact821 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.PuncturedKnasterKuratowskiFan)))

private theorem fact2017 : R0Space TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact814 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : CompletelyRegularSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic5 _ _ _ fact2016 fact2017 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : PerfectlyNormalSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic4 _ _ fact820 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : CompletelyNormalSpace TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact2019 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
    TopologyByExample.PuncturedKnasterKuratowskiFan.not_isCompletelyMetrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(DiscreteTopology TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic1 _ _ fact2021 (fun _ ↦ «conditional_rule.discrete-implies-completely-metrizable» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(PreconnectedSpace TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic38 _ _ _ fact813 fact2022 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic1 _ _ fact2023 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic0 _ _ fact2024 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(LocallyConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic39 _ _ _ fact813 fact2022 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(LocallyPathConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic7 _ _ _ fact853 fact2022 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic0 _ _ fact2027 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic0 _ _ fact2023 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic1 _ _ fact2029 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic1 _ _ fact2023 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(ZeroDimensionalSpace TopologyByExample.PuncturedKnasterKuratowskiFan)
    :=
  propLogic48 _ _ _ fact815 fact858 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

private theorem fact2033 : SecondCountableTopology TopologyByExample.PuncturedKnasterKuratowskiFan
    := inferInstance

private theorem fact2034 : ¬(SigmaCompactSpace TopologyByExample.PuncturedKnasterKuratowskiFan) :=
    TopologyByExample.PuncturedKnasterKuratowskiFan.not_sigmaCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic12 _ _ _ fact2033 fact2034 (fun _ _ ↦
    «conditional_rule.scattered-second-countable-implies-sigma-compact» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

private theorem fact2036 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact2019 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan :=
  propLogic3 _ _ fact2036 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(CompactSpace TopologyByExample.PuncturedKnasterKuratowskiFan) :=
  propLogic0 _ _ fact2034 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(TopologyByExample.BiconnectedSpace ℚ) :=
  propLogic253 _ _ _ _ _ fact2000 Shared03.fact759 Shared03.fact779 Shared03.fact1058 (fun _ _ _ _
    ↦ «conditional_rule.sigma-compact-t2-normal-biconnected-implies-subsingleton» (X := (ℚ)))

private theorem fact2040 : TopologyByExample.HomogeneousSpace ℚ :=
  propLogic4 _ _ Shared03.fact1049 (fun _ ↦ «conditional_rule.bihomogeneous-implies-homogeneous» (X
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(TopologyByExample.HasDispersionPoint ℚ) :=
  propLogic180 _ _ _ _ fact2040 Shared03.fact760 Shared03.fact1058 (fun _ _ _ ↦
    «conditional_rule.homogeneous-has-dispersion-point-t1-implies-subsingleton» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : T0Space (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact81 Shared02.fact1055
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : T1Space (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact67 Shared02.fact1038
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : T2Space (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact44 Shared02.fact1046
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : T25Space (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared00.fact965 Shared02.fact1057
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : TopologyByExample.FunctionallyHausdorffSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared00.fact945 Shared02.fact1036
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : RegularSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared03.fact820 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : CompletelyRegularSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared03.fact819 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : NormalSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact216 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : CompletelyNormalSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact178 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : PerfectlyNormalSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact218 Shared02.fact1025
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : PreconnectedSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact182 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1050
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space) :=
  propLogic0 _ _ Shared02.fact1050 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected»
    (X := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 fact2054
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1032
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1043
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1045
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2059 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := by
  have h4356 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h4356

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  have _h4357 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := condition2059
  propLogic110 _ _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact182 Shared02.fact1029
    Shared00.fact948 («conditional_rule.wedge-not-biconnected-left» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact2060 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1054
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared00.fact962
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1051
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1056
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1058
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1052
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(DiscreteTopology (sp29)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared02.fact1033
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : TopologicalSpace.MetrizableSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact217 Shared02.fact1022
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : TopologicalSpace.IsCompletelyMetrizableSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact197 Shared02.fact1024
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact188 Shared02.fact1031
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(CompactSpace (sp29)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ParacompactSpace (sp29) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact1040 Shared01.fact221 Shared02.fact1048
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(T0Space (sp10)) :=
  propLogic47 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(T1Space (sp10)) :=
  propLogic1 _ _ fact2074 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(T2Space (sp10)) :=
  propLogic1 _ _ fact2075 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(T25Space (sp10)) :=
  propLogic1 _ _ fact2076 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic0 _ _ fact2077 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : RegularSpace (sp10) :=
  propLogic45 _ _ _ fact902 fact925 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : CompletelyRegularSpace (sp10) :=
  propLogic43 _ _ _ fact902 fact927 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : NormalSpace (sp10) :=
  propLogic45 _ _ _ fact902 fact931 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic44 _ _ _ fact902 fact937 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic46 _ _ _ fact902 fact966 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : PreconnectedSpace (sp10) :=
  propLogic43 _ _ _ fact902 fact940 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic46 _ _ _ fact902 fact956 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic44 _ _ _ fact902 fact958 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic46 _ _ _ fact902 fact953 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic46 _ _ _ fact902 fact961
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic47 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic24 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact2090 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic47 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic47 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic0 _ _ fact2093 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic1 _ _ fact2094 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic47 _ _ fact902 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic0 _ _ fact2074 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(DiscreteTopology (sp10)) :=
  propLogic0 _ _ fact2087 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic0 _ _ fact2083 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic0 _ _ fact2099 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic43 _ _ _ fact902 fact987
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : CompactSpace (sp10) :=
  propLogic43 _ _ _ fact902 fact930 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ParacompactSpace (sp39) :=
  propLogic14 _ _ fact1916 («conditional_rule.pathless-cone-paracompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ParacompactSpace (sp10) :=
  propLogic45 _ _ _ fact902 fact2103 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(T0Space (sp30)) :=
  propLogic47 _ _ Shared02.fact1040 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(T1Space (sp30)) :=
  propLogic1 _ _ fact2105 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(T2Space (sp30)) :=
  propLogic1 _ _ fact2106 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(T25Space (sp30)) :=
  propLogic1 _ _ fact2107 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic0 _ _ fact2108 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : RegularSpace (sp30) :=
  propLogic45 _ _ _ Shared02.fact1040 Shared02.fact1027
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : CompletelyRegularSpace (sp30) :=
  propLogic43 _ _ _ Shared02.fact1040 Shared02.fact1028
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : NormalSpace (sp30) :=
  propLogic45 _ _ _ Shared02.fact1040 Shared02.fact1047
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : CompletelyNormalSpace (sp30) :=
  propLogic43 _ _ _ Shared02.fact1040 Shared02.fact1026
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : PerfectlyNormalSpace (sp30) :=
  propLogic45 _ _ _ Shared02.fact1040 Shared02.fact1025
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : PreconnectedSpace (sp30) :=
  propLogic43 _ _ _ Shared02.fact1040 Shared02.fact1029
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  propLogic46 _ _ _ Shared02.fact1040 Shared02.fact1050
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic44 _ _ _ Shared02.fact1040 fact2054
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic46 _ _ _ Shared02.fact1040 Shared02.fact1032
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic46 _ _ _ Shared02.fact1040 Shared02.fact1043
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic47 _ _ Shared02.fact1040
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic24 _ _ Shared02.fact1040 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact2121 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic47 _ _ Shared02.fact1040
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic47 _ _ Shared02.fact1040
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic0 _ _ fact2124 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic1 _ _ fact2125 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic47 _ _ Shared02.fact1040 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic0 _ _ fact2105 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(DiscreteTopology (sp30)) :=
  propLogic0 _ _ fact2118 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic0 _ _ fact2107 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic0 _ _ fact2130 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic43 _ _ _ Shared02.fact1040 Shared02.fact1031
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : CompactSpace (sp30) :=
  propLogic43 _ _ _ Shared02.fact1040 Shared02.fact1021
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ParacompactSpace (sp30) :=
  propLogic45 _ _ _ Shared02.fact1040 Shared02.fact1048
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(T0Space (sp9)) :=
  propLogic97 _ _ _ fact1645 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(T1Space (sp9)) :=
  propLogic97 _ _ _ fact1647 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(T2Space (sp9)) :=
  propLogic97 _ _ _ fact1651 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(T25Space (sp9)) :=
  propLogic97 _ _ _ fact1653 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic97 _ _ _ fact1655 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(RegularSpace (sp9)) :=
  propLogic97 _ _ _ fact1650 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic97 _ _ _ fact1658 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : NormalSpace (sp9) :=
  propLogic138 _ _ _ Shared03.fact468 fact1660 («conditional_rule.sum-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic97 _ _ _ fact1662 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic97 _ _ _ fact1664 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

private theorem condition2145 : Nonempty (sp46) := by
  have h4529 : Nonempty (sp46) := inferInstance
  exact h4529

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(PreconnectedSpace (sp9)) :=
  have _h4528 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4530 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  have _h4533 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4534 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic0 _ _ fact2147 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : LocallyConnectedSpace (sp9) :=
  propLogic138 _ _ _ Shared03.fact417 fact1672 («conditional_rule.sum-locally-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact1676 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic0 _ _ fact2146 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic8 _ _ _ fact2149 fact2147 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  have _h4549 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4550 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact1682 («conditional_rule.sum-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic97 _ _ _ fact1684 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic97 _ _ _ fact1686 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic97 _ _ _ fact1688 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic97 _ _ _ fact1690 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(DiscreteTopology (sp9)) :=
  propLogic97 _ _ _ fact1692 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic97 _ _ _ fact1694 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic97 _ _ _ fact1696 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic138 _ _ _ Shared03.fact445 fact1698 («conditional_rule.sum-countably-metacompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : CompactSpace (sp46) :=
  propLogic43 _ _ _ Shared03.fact1031 Shared03.fact1011
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : CompactSpace (sp9) :=
  propLogic138 _ _ _ Shared03.fact442 fact2164 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ParacompactSpace (sp9) :=
  propLogic138 _ _ _ Shared02.fact504 fact1701 («conditional_rule.sum-paracompact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : T0Space (sp37) :=
  propLogic138 _ _ _ Shared03.fact941 Shared03.fact1029 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(T1Space (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(T2Space (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(T25Space (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(RegularSpace (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : NormalSpace (sp37) :=
  propLogic138 _ _ _ Shared03.fact468 Shared03.fact1037 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic97 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(PreconnectedSpace (sp37)) :=
  have _h4597 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4598 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h4601 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4602 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact2178 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : LocallyConnectedSpace (sp37) :=
  propLogic138 _ _ _ Shared03.fact417 Shared03.fact1035 («conditional_rule.sum-locally-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact2177 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic8 _ _ _ fact2180 fact2178 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h4617 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition135
  have _h4618 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(DiscreteTopology (sp37)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic138 _ _ _ Shared03.fact445 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : CompactSpace (sp37) :=
  propLogic138 _ _ _ Shared03.fact442 Shared03.fact1011 («conditional_rule.sum-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ParacompactSpace (sp37) :=
  propLogic138 _ _ _ Shared02.fact504 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : T0Space (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact941 Shared03.fact1029
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T1Space (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T2Space (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(T25Space (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(RegularSpace (sp15)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : NormalSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact468 Shared03.fact1037
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : PreconnectedSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact437 Shared03.fact1022
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact455 Shared03.fact1040
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : LocallyConnectedSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact417 Shared03.fact1035
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h4675 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition264
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact437 Shared03.fact1022
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact2213 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(DiscreteTopology (sp15)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact445 Shared03.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : CompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact442 Shared03.fact1011
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ParacompactSpace (sp15) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared02.fact504 Shared03.fact1038
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : T0Space (sp4) :=
  propLogic105 _ _ fact2197 («conditional_rule.uniform-cone-t0» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(T1Space (sp4)) :=
  propLogic107 _ _ fact2198 («conditional_rule.uniform-cone-t1» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(T2Space (sp4)) :=
  propLogic32 _ _ fact2199 («conditional_rule.uniform-cone-t2-reflection» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(T25Space (sp4)) :=
  propLogic107 _ _ fact2200 («conditional_rule.uniform-cone-urysohn» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic107 _ _ fact2201 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(RegularSpace (sp4)) :=
  propLogic32 _ _ fact2202 («conditional_rule.uniform-cone-regular-reflection» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic107 _ _ fact2203 («conditional_rule.uniform-cone-completely-regular» (X := (sp15)))

private theorem fact2234 : CountablyCompactSpace (sp15) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact1031 Shared03.fact443 Shared03.fact1023
    («conditional_rule.wedge-countably-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.PosetTwoZeros)))

private theorem fact2235 : TopologyByExample.CountablyParacompactSpace (sp15) :=
  propLogic4 _ _ fact2234 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : NormalSpace (sp4) :=
  propLogic80 _ _ _ fact2204 fact2235 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic32 _ _ fact2205 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic13 _ _ fact2206 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : PreconnectedSpace (sp4) :=
  propLogic3 _ _ fact2239 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : LocallyConnectedSpace (sp4) :=
  propLogic4 _ _ fact2210 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic32 _ _ fact2211 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic0 _ _ fact2243 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp4)))

private theorem condition2245 : Nonempty (sp15) := by
  have h4740 : Nonempty (sp15) := inferInstance
  exact h4740

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h4741 : Nonempty (sp15) := condition2245
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact2246 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  have _h4746 : Nonempty (sp15) := condition2245
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic1 _ _ fact2228 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic1 _ _ fact2228 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic1 _ _ fact2229 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(ZeroDimensionalSpace (sp4)) :=
  have _h4755 : Nonempty (sp15) := condition2245
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  have _h4758 : Nonempty (sp15) := condition2245
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic32 _ _ fact2222 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(DiscreteTopology (sp4)) :=
  propLogic0 _ _ fact2254 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic32 _ _ fact2223 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic105 _ _ fact2224 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : CompactSpace (sp4) :=
  have _h4769 : Nonempty (sp15) := condition2245
  propLogic4 _ _ fact2225 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ParacompactSpace (sp4) :=
  propLogic14 _ _ fact2226 («conditional_rule.uniform-cone-paracompact» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : T0Space (sp41) :=
  propLogic138 _ _ _ Shared01.fact755 Shared03.fact1029 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(T1Space (sp41)) :=
  propLogic100 _ _ _ Shared01.fact764 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(T2Space (sp41)) :=
  propLogic100 _ _ _ Shared01.fact765 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(T25Space (sp41)) :=
  propLogic100 _ _ _ Shared01.fact769 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact754 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(RegularSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact738 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact745 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(NormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact761 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact744 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact763 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(PreconnectedSpace (sp41)) :=
  have _h4794 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h4795 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h4798 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h4799 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact2271 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : LocallyConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact759 Shared03.fact1035 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : LocallyPathConnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact760 Shared03.fact1036
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic97 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact2270 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic8 _ _ _ fact2273 fact2271 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h4814 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h4815 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact767 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact766 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact768 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact770 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact733 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(DiscreteTopology (sp41)) :=
  propLogic100 _ _ _ Shared01.fact734 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact739 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared01.fact740 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact750 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : CompactSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact736 Shared03.fact1011 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ParacompactSpace (sp41) :=
  propLogic138 _ _ _ Shared01.fact762 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(T0Space (sp13)) :=
  propLogic93 _ _ _ fact1645 («conditional_rule.sum-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(T1Space (sp13)) :=
  propLogic93 _ _ _ fact1647 («conditional_rule.sum-t1» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(T2Space (sp13)) :=
  propLogic93 _ _ _ fact1651 («conditional_rule.sum-t2» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(T25Space (sp13)) :=
  propLogic93 _ _ _ fact1653 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic93 _ _ _ fact1655 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(RegularSpace (sp13)) :=
  propLogic93 _ _ _ fact1650 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic93 _ _ _ fact1658 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : NormalSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1037 fact1660 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic93 _ _ _ fact1662 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic93 _ _ _ fact1664 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : ¬(PreconnectedSpace (sp13)) :=
  have _h4860 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4861 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  have _h4864 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4865 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic0 _ _ fact2301 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : LocallyConnectedSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1035 fact1672 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : LocallyPathConnectedSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1036 fact1674 («conditional_rule.sum-locally-path-connected» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact1676 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic0 _ _ fact2300 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact2303 fact2301 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  have _h4880 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4881 : Nonempty (sp46) := condition2145
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact1682 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic93 _ _ _ fact1684 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic93 _ _ _ fact1686 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic93 _ _ _ fact1688 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic93 _ _ _ fact1690 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(DiscreteTopology (sp13)) :=
  propLogic93 _ _ _ fact1692 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic93 _ _ _ fact1694 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic93 _ _ _ fact1696 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1025 fact1698 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : CompactSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1011 fact2164 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ParacompactSpace (sp13) :=
  propLogic137 _ _ _ Shared03.fact1038 fact1701 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (sp46)))

private theorem fact2320 : T0Space (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic105 _ _ Shared03.fact1029 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : T0Space (sp20) :=
  propLogic138 _ _ _ Shared03.fact1029 fact2320 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(T1Space (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(T2Space (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(T25Space (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(RegularSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic80 _ _ _ Shared03.fact1037 Shared03.fact1024
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : NormalSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1037 fact2328 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

private theorem condition2332 : Nonempty (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) := by
  have h4931 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)) :=
    inferInstance
  exact h4931

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(PreconnectedSpace (sp20)) :=
  have _h4930 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4932 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)) :=
    condition2332
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  have _h4935 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4936 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)) :=
    condition2332
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic0 _ _ fact2334 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic4 _ _ Shared03.fact1035 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : LocallyConnectedSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1035 fact2336 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic18 _ _ Shared03.fact1036 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : LocallyPathConnectedSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1036 fact2338 («conditional_rule.sum-locally-path-connected» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic0 _ _ fact2333 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic8 _ _ _ fact2337 fact2334 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  have _h4955 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h4956 : Nonempty (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)) :=
    condition2332
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

private theorem fact2348 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) :=
  have _h4968 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic97 _ _ _ fact2348 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(DiscreteTopology (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic100 _ _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)) :=
  propLogic105 _ _ Shared03.fact1025 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1025 fact2353 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  have _h4983 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic4 _ _ Shared03.fact1011 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : CompactSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1011 fact2355 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic14 _ _ Shared03.fact1038 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ParacompactSpace (sp20) :=
  propLogic138 _ _ _ Shared03.fact1038 fact2357 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic24 _ _ Shared03.fact1031 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact2359 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : T0Space (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1029 fact2320
    («conditional_rule.wedge-t0» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(T1Space (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1041 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(T2Space (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1042 («conditional_rule.wedge-t2»
    (X := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(T25Space (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(RegularSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : NormalSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1037 fact2328
    («conditional_rule.wedge-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1013
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic3 _ _ fact2372 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1022 fact2373
    («conditional_rule.wedge-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1040 fact2372
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1009
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : LocallyConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1035 fact2336
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : LocallyPathConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1036 fact2338
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1034
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

private theorem fact2380 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))) :=
  have _h5035 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 fact2361 fact2380
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic8 _ _ _ fact2375 fact2381 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic8 _ _ _ fact2377 fact2381 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1044
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1043
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1045
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1048
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact1031 fact2361 fact2348 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(DiscreteTopology (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1027
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1014
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1015
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1025 fact2353
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : CompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1011 fact2355
    («conditional_rule.wedge-compact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ParacompactSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact1031 fact2361 Shared03.fact1038 fact2357
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(T0Space (sp18)) :=
  propLogic47 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(T1Space (sp18)) :=
  propLogic1 _ _ fact2395 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp18)))

private theorem fact2397 : WeaklyLocallyCompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic105 _ _ Shared03.fact1011 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2398 : WeaklyLocallyCompactSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2397
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

private theorem fact2399 : ¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic32 _ _ Shared03.fact1018 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(RegularSpace (sp18)) :=
  propLogic46 _ _ _ fact2361 fact2399 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(T2Space (sp18)) :=
  propLogic39 _ _ _ fact2398 fact2400 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(T25Space (sp18)) :=
  propLogic1 _ _ fact2401 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic0 _ _ fact2402 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp18)))

private theorem fact2404 : ¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic107 _ _ Shared03.fact1019 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic44 _ _ _ fact2361 fact2404 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12
