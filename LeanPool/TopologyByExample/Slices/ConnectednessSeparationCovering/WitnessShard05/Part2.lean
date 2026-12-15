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
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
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
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic71 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared02.fact1080 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : T0Space (sp73) :=
  propLogic138 _ _ _ Shared03.fact182 Shared02.fact538 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(T1Space (sp73)) :=
  propLogic97 _ _ _ Shared02.fact548 («conditional_rule.sum-t1» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(T2Space (sp73)) :=
  propLogic97 _ _ _ Shared02.fact550 («conditional_rule.sum-t2» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(T25Space (sp73)) :=
  propLogic97 _ _ _ Shared02.fact554 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic97 _ _ _ Shared02.fact537 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(RegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(NormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1058 : Nonempty TopologyByExample.IntegerBroom := by
  have h2546 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h2546

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(PreconnectedSpace (sp73)) :=
  have _h2545 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h2547 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h2550 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h2551 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact1060 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(LocallyConnectedSpace (sp73)) :=
  propLogic97 _ _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(LocallyPathConnectedSpace (sp73)) :=
  propLogic97 _ _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic97 _ _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact1059 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact1065 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h2566 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h2567 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(DiscreteTopology (sp73)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact170 Shared02.fact533
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(CompactSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(ParacompactSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : T0Space (sp46) :=
  propLogic178 _ _ Shared03.fact741 Shared03.fact741 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : T1Space (sp46) :=
  propLogic178 _ _ Shared03.fact735 Shared03.fact735 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : T2Space (sp46) :=
  propLogic178 _ _ Shared03.fact734 Shared03.fact734 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : T25Space (sp46) :=
  propLogic178 _ _ Shared01.fact274 Shared01.fact274 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic179 _ _ Shared03.fact743 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : RegularSpace (sp46) :=
  propLogic178 _ _ Shared03.fact721 Shared03.fact721 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic179 _ _ Shared03.fact744 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(NormalSpace (sp46)) :=
  propLogic179 _ _ Shared03.fact727 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact260 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact270 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1089 : Nonempty TopologyByExample.HewittCondensedComb := by
  have h2612 : Nonempty TopologyByExample.HewittCondensedComb := inferInstance
  exact h2612

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(PreconnectedSpace (sp46)) :=
  have _h2613 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h2614 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h2617 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h2618 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1091 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic179 _ _ Shared03.fact723 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic179 _ _ Shared03.fact724 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact268 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1090 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact266 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic12 _ _ _ fact1080 fact1097 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h2635 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h2636 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact272 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact273 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact275 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact271 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(DiscreteTopology (sp46)) :=
  propLogic179 _ _ Shared01.fact263 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact252 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact253 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic178 _ _ Shared01.fact262 Shared01.fact262 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(CompactSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact250 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(ParacompactSpace (sp46)) :=
  propLogic179 _ _ Shared01.fact269 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : T0Space (sp21) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared01.fact727 Shared02.fact330
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : T1Space (sp21) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact371 Shared02.fact329
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : T2Space (sp21) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact370 Shared02.fact356
    («conditional_rule.wedge-t2» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : T25Space (sp21) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared00.fact1066 Shared02.fact355
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : RegularSpace (sp21) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact377 Shared02.fact328
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(NormalSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : PreconnectedSpace (sp21) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact383 Shared02.fact337
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.PathPreconnectedSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h2691 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := condition111
  propLogic110 _ _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact383 Shared02.fact337
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1126 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(DiscreteTopology (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared03.fact387 Shared02.fact343
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(CompactSpace (sp21)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(ParacompactSpace (sp21)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared02.fact346 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : T0Space (sp31) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact182 Shared02.fact538
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(T1Space (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(T2Space (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(T25Space (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(RegularSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(NormalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : PreconnectedSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact169 Shared02.fact530
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact153 Shared02.fact529
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic8 _ _ _ fact1151 fact1156 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp31)))

private theorem fact1158 : ¬(TopologyByExample.UltraconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 fact924
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic141 _ _ _ _ fact1151 fact1154 fact1158 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp31)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(DiscreteTopology (sp31)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact170 Shared02.fact533
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(CompactSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(ParacompactSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact539 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ Shared03.fact737 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact1171 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic81 _ _ _ Shared03.fact737 Shared01.fact240
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic24 _ _ Shared03.fact737 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(T2Space (sp48)) :=
  propLogic10 _ _ _ fact1173 fact1174 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact1175 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact1176 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : RegularSpace (sp48) :=
  propLogic81 _ _ _ Shared03.fact737 Shared03.fact721
    («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic120 _ _ _ Shared03.fact737 Shared03.fact744
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(NormalSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared03.fact727
    («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic120 _ _ _ Shared03.fact737 Shared01.fact260
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared01.fact270
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : PreconnectedSpace (sp48) :=
  propLogic61 _ _ _ Shared03.fact737 Shared01.fact261
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared03.fact723
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared03.fact724
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared03.fact737
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ Shared03.fact737 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact1187 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared03.fact737
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ Shared03.fact737
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact1190 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact1175 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ Shared03.fact737 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact1171 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

private theorem fact1195 : ¬(WeaklyLocallyCompactSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared03.fact745
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact1195 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact1182 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact1197 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic61 _ _ _ Shared03.fact737 Shared01.fact262
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(CompactSpace (sp48)) :=
  propLogic120 _ _ _ Shared03.fact737 Shared01.fact250
    («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(ParacompactSpace (sp48)) :=
  propLogic84 _ _ _ Shared03.fact737 Shared01.fact269
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : T0Space (sp63) :=
  propLogic105 _ _ Shared03.fact741 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : T1Space (sp63) :=
  propLogic105 _ _ Shared03.fact735 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : T2Space (sp63) :=
  propLogic4 _ _ Shared03.fact734 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : T25Space (sp63) :=
  propLogic105 _ _ Shared01.fact274 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic107 _ _ Shared03.fact743 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : RegularSpace (sp63) :=
  propLogic4 _ _ Shared03.fact721 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic107 _ _ Shared03.fact744 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(NormalSpace (sp63)) :=
  propLogic32 _ _ Shared03.fact727 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic32 _ _ Shared01.fact260 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic13 _ _ Shared01.fact270 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : PreconnectedSpace (sp63) :=
  propLogic3 _ _ fact1212 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : TopologyByExample.ArcConnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic32 _ _ Shared03.fact723 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic32 _ _ Shared03.fact724
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact1216 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  have _h2876 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact1218 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  have _h2881 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedComb)))

private theorem fact1221 : ¬(Subsingleton (sp63)) :=
  propLogic1 _ _ fact1218 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic48 _ _ _ fact1212 fact1221 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic32 _ _ Shared01.fact252 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact1223 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic9 _ _ _ fact1213 fact1224 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic1 _ _ fact1206 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h2896 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  have _h2899 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic32 _ _ Shared01.fact253
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic105 _ _ Shared01.fact262 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(CompactSpace (sp63)) :=
  propLogic32 _ _ Shared01.fact250 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(ParacompactSpace (sp63)) :=
  propLogic13 _ _ Shared01.fact269 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : T0Space (sp82) :=
  propLogic138 _ _ _ Shared02.fact202 Shared03.fact182 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : T1Space (sp82) :=
  propLogic138 _ _ _ Shared02.fact183 Shared03.fact173 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(T2Space (sp82)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(T25Space (sp82)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(RegularSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(CompletelyRegularSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(NormalSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(CompletelyNormalSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(PerfectlyNormalSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

private theorem condition1243 : Nonempty (CofiniteTopology ℕ) := by
  have h2931 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h2931
  have h2930 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h2931
    exact (inferInstance))
  exact h2930

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(PreconnectedSpace (sp82)) :=
  have _h2932 : Nonempty (CofiniteTopology ℕ) := condition1243
  have _h2933 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TopologyByExample.PathPreconnectedSpace (sp82)) :=
  have _h2936 : Nonempty (CofiniteTopology ℕ) := condition1243
  have _h2937 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(TopologyByExample.ArcConnectedSpace (sp82)) :=
  propLogic0 _ _ fact1245 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp82)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : LocallyConnectedSpace (sp82) :=
  propLogic138 _ _ _ Shared02.fact199 Shared03.fact178 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(LocallyPathConnectedSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TopologyByExample.BiconnectedSpace (sp82)) :=
  propLogic0 _ _ fact1244 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp82)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp82)) :=
  propLogic97 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TopologyByExample.HasDispersionPoint (sp82)) :=
  propLogic12 _ _ _ fact1234 fact1251 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp82)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.StronglyConnectedSpace (sp82)) :=
  have _h2954 : Nonempty (CofiniteTopology ℕ) := condition1243
  have _h2955 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TotallyDisconnectedSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(TotallySeparatedSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(ZeroDimensionalSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologyByExample.ScatteredSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(DiscreteTopology (sp82)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologicalSpace.MetrizableSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp82)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : TopologyByExample.CountablyMetacompactSpace (sp82) :=
  propLogic138 _ _ _ Shared02.fact191 Shared03.fact170
    («conditional_rule.sum-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(CompactSpace (sp82)) :=
  propLogic97 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(ParacompactSpace (sp82)) :=
  propLogic97 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : T0Space (sp50) :=
  propLogic138 _ _ _ Shared03.fact182 Shared02.fact330 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : T1Space (sp50) :=
  propLogic138 _ _ _ Shared03.fact173 Shared02.fact329 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : T2Space (sp50) :=
  propLogic138 _ _ _ Shared03.fact152 Shared02.fact356 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : T25Space (sp50) :=
  propLogic138 _ _ _ Shared03.fact151 Shared02.fact355 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic97 _ _ _ Shared02.fact332 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(RegularSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(CompletelyRegularSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(NormalSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(PreconnectedSpace (sp50)) :=
  have _h2998 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h2999 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h3002 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3003 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact1275 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : LocallyConnectedSpace (sp50) :=
  propLogic138 _ _ _ Shared03.fact178 Shared02.fact336 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic97 _ _ _ Shared02.fact338 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic97 _ _ _ Shared02.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic0 _ _ fact1274 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic12 _ _ _ fact1265 fact1281 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h3020 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3021 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(DiscreteTopology (sp50)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic138 _ _ _ Shared03.fact170 Shared02.fact343
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(CompactSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(ParacompactSpace (sp50)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : T0Space (sp59) :=
  propLogic137 _ _ _ Shared03.fact182 Shared03.fact941 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : T1Space (sp59) :=
  propLogic137 _ _ _ Shared03.fact173 Shared00.fact657 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : T2Space (sp59) :=
  propLogic137 _ _ _ Shared03.fact152 Shared01.fact890 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : T25Space (sp59) :=
  propLogic137 _ _ _ Shared03.fact151 Shared00.fact666 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.FunctionallyHausdorffSpace (sp59) :=
  propLogic137 _ _ _ Shared03.fact150 Shared00.fact636
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(RegularSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(NormalSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition1304 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h3065 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h3065

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(PreconnectedSpace (sp59)) :=
  have _h3064 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3066 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1304
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h3069 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3070 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1304
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1306 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : LocallyConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared03.fact178 Shared03.fact417 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1305 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic12 _ _ _ fact1295 fact1312 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h3087 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3088 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1304
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(DiscreteTopology (sp59)) :=
  propLogic68 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared03.fact170 Shared03.fact445
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(CompactSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(ParacompactSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(T0Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(T1Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(T2Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(T25Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact332 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : RegularSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact328 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact333 («conditional_rule.sum-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(NormalSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact341 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact342 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact352 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(PreconnectedSpace (sp65)) :=
  have _h3131 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h3132 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h3135 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h3136 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1336 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : LocallyConnectedSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact631 Shared02.fact336 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact338 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1335 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic8 _ _ _ fact1338 fact1336 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h3151 : Nonempty (WithTopology Bool ⊤) := condition306
  have _h3152 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact353 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact357 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact358 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact354 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(DiscreteTopology (sp65)) :=
  propLogic93 _ _ _ Shared02.fact344 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact350 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact339 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact1180 Shared02.fact343
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(CompactSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact335 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(ParacompactSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact351 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : T0Space (sp30) :=
  propLogic178 _ _ Shared03.fact219 Shared03.fact219 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : T1Space (sp30) :=
  propLogic178 _ _ Shared03.fact209 Shared03.fact209 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : T2Space (sp30) :=
  propLogic178 _ _ Shared03.fact187 Shared03.fact187 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : T25Space (sp30) :=
  propLogic178 _ _ Shared03.fact223 Shared03.fact223 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact208 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : RegularSpace (sp30) :=
  propLogic178 _ _ Shared03.fact190 Shared03.fact190 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact194 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(NormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact201 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact202 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact217 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1365 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := by
  have h3197 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := inferInstance
  exact h3197

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(PreconnectedSpace (sp30)) :=
  have _h3198 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h3199 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  have _h3202 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h3203 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic0 _ _ fact1367 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : LocallyConnectedSpace (sp30) :=
  propLogic178 _ _ Shared03.fact197 Shared03.fact197 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact192 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact213 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact1366 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact220 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic12 _ _ _ fact1356 fact1373 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  have _h3220 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h3221 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact221 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact222 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact205 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact218 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(DiscreteTopology (sp30)) :=
  propLogic179 _ _ Shared03.fact206 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact215 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact198 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic178 _ _ Shared03.fact204 Shared03.fact204 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(CompactSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact196 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(ParacompactSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact216 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : T0Space (sp41) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact202 Shared03.fact182
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : T1Space (sp41) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact183 Shared03.fact173
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(T2Space (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(T25Space (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(RegularSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(NormalSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : PreconnectedSpace (sp41) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact189 Shared03.fact169
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : LocallyConnectedSpace (sp41) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact199 Shared03.fact178
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic12 _ _ _ fact1387 fact1402 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic12 _ _ _ fact1387 fact1402 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(DiscreteTopology (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared02.fact191 Shared03.fact170
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(CompactSpace (sp41)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(ParacompactSpace (sp41)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact175 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact182 Shared02.fact330
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : T1Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact173 Shared02.fact329
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : T2Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact152 Shared02.fact356
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : T25Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact151 Shared02.fact355
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(RegularSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(NormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact169 Shared02.fact337
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(TopologyByExample.PathPreconnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : LocallyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact178 Shared02.fact336
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h3336 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := condition111
  propLogic69 _ _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact169 Shared02.fact337
    fact501 («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1432 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact170 Shared02.fact343
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(ParacompactSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact346 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : T0Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact162 Shared03.fact182
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : T1Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact167 Shared03.fact173
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : T2Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact176 Shared03.fact152
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : T25Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact192 Shared03.fact151
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : TopologyByExample.FunctionallyHausdorffSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact163 Shared03.fact150
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(RegularSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(NormalSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : PreconnectedSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact351 Shared03.fact169
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : LocallyConnectedSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact178 Shared03.fact178
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

private theorem condition1462 : Nontrivial (OnePoint TopologyByExample.LongRay) := by
  have h3397 : Nontrivial (OnePoint TopologyByExample.LongRay) := inferInstance
  exact h3397

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  have _h3398 : Nontrivial (OnePoint TopologyByExample.LongRay) := condition1462
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact351 Shared03.fact169
    fact501 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.LongRay)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact1463 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(DiscreteTopology (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared00.fact158 Shared03.fact170
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(CompactSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(ParacompactSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact175 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(T0Space (sp43)) :=
  propLogic47 _ _ Shared02.fact346 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(T1Space (sp43)) :=
  propLogic1 _ _ fact1477 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(T2Space (sp43)) :=
  propLogic1 _ _ fact1478 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(T25Space (sp43)) :=
  propLogic1 _ _ fact1479 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic0 _ _ fact1480 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : RegularSpace (sp43) :=
  propLogic81 _ _ _ Shared02.fact346 Shared02.fact328
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic120 _ _ _ Shared02.fact346 Shared02.fact333
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(NormalSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact341
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic120 _ _ _ Shared02.fact346 Shared02.fact342
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact352
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : PreconnectedSpace (sp43) :=
  propLogic61 _ _ _ Shared02.fact346 Shared02.fact337
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact326
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic120 _ _ _ Shared02.fact346 Shared02.fact327
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : LocallyConnectedSpace (sp43) :=
  propLogic81 _ _ _ Shared02.fact346 Shared02.fact336
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact338
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic47 _ _ Shared02.fact346
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic24 _ _ Shared02.fact346 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1493 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic47 _ _ Shared02.fact346
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic47 _ _ Shared02.fact346
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic0 _ _ fact1496 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic1 _ _ fact1497 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic47 _ _ Shared02.fact346 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic0 _ _ fact1477 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp43)))

private theorem fact1501 : ¬(WeaklyLocallyCompactSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact334
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(DiscreteTopology (sp43)) :=
  propLogic0 _ _ fact1501 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic0 _ _ fact1486 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic8 _ _ _ fact1490 fact1491 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic61 _ _ _ Shared02.fact346 Shared02.fact343
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(CompactSpace (sp43)) :=
  propLogic120 _ _ _ Shared02.fact346 Shared02.fact335
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(ParacompactSpace (sp43)) :=
  propLogic84 _ _ _ Shared02.fact346 Shared02.fact351
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : T0Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1119 Shared02.fact330
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : T1Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1105 Shared02.fact329
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : T2Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1104 Shared02.fact356
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : T25Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1123 Shared02.fact355
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : RegularSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1091 Shared02.fact328
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(NormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : PreconnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1094 Shared02.fact337
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : LocallyConnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1109 Shared02.fact336
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h3521 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := condition111
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1094 Shared02.fact337
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(DiscreteTopology (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared01.fact1098 Shared02.fact343
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(CompactSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(ParacompactSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact346 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : T0Space (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact182 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(T1Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact841
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(T2Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact842
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(T25Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact846
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact817
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(RegularSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(NormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact169 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact153 Shared02.fact833
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact802
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : LocallyConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact178 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact829
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared02.fact825
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic8 _ _ _ fact1549 fact1554 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic8 _ _ _ fact1551 fact1552 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(DiscreteTopology (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact170 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(CompactSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(ParacompactSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared02.fact818 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(T0Space (sp40)) :=
  propLogic47 _ _ Shared03.fact211 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(T1Space (sp40)) :=
  propLogic1 _ _ fact1568 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact188
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic24 _ _ Shared03.fact211 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(T2Space (sp40)) :=
  propLogic10 _ _ _ fact1570 fact1571 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(T25Space (sp40)) :=
  propLogic1 _ _ fact1572 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic0 _ _ fact1573 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : RegularSpace (sp40) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact190
    («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact194
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(NormalSpace (sp40)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact201
    («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact202
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact217
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : PreconnectedSpace (sp40) :=
  propLogic61 _ _ _ Shared03.fact211 Shared03.fact203
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : LocallyConnectedSpace (sp40) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact197
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact192
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ Shared03.fact211 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1584 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1587 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic1 _ _ fact1572 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact211 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic0 _ _ fact1568 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp40)))

private theorem fact1592 : ¬(WeaklyLocallyCompactSpace (sp40)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact195
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(DiscreteTopology (sp40)) :=
  propLogic0 _ _ fact1592 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic0 _ _ fact1579 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic8 _ _ _ fact1581 fact1582 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic61 _ _ _ Shared03.fact211 Shared03.fact204
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(CompactSpace (sp40)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact196
    («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(ParacompactSpace (sp40)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact216
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : T0Space (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact182 Shared03.fact942
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(T1Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact943
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(T2Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact944
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(T25Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact948
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact921
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(RegularSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(NormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : PreconnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact169 Shared03.fact917
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact153 Shared03.fact930
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : TopologyByExample.ArcConnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact154 Shared03.fact911
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : LocallyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact178 Shared03.fact925
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact926
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact924
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic8 _ _ _ fact1610 fact1615 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact1612 fact1613 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(DiscreteTopology (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact170 Shared03.fact919
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(CompactSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(ParacompactSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact922 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(T0Space (sp39)) :=
  propLogic47 _ _ Shared03.fact211 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(T1Space (sp39)) :=
  propLogic1 _ _ fact1629 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(T2Space (sp39)) :=
  propLogic1 _ _ fact1630 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(T25Space (sp39)) :=
  propLogic1 _ _ fact1631 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic0 _ _ fact1632 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : RegularSpace (sp39) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact190
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact194
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(NormalSpace (sp39)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact201
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact202
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact217
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : PreconnectedSpace (sp39) :=
  propLogic61 _ _ _ Shared03.fact211 Shared03.fact203
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : TopologyByExample.PathPreconnectedSpace (sp39) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact188
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : TopologyByExample.ArcConnectedSpace (sp39) :=
  propLogic61 _ _ _ Shared03.fact211 Shared03.fact189
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : LocallyConnectedSpace (sp39) :=
  propLogic81 _ _ _ Shared03.fact211 Shared03.fact197
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact192
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic24 _ _ Shared03.fact211 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact1645 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic47 _ _ Shared03.fact211
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic0 _ _ fact1648 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic1 _ _ fact1649 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic47 _ _ Shared03.fact211 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic0 _ _ fact1629 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp39)))

private theorem fact1653 : ¬(WeaklyLocallyCompactSpace (sp39)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact195
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(DiscreteTopology (sp39)) :=
  propLogic0 _ _ fact1653 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic0 _ _ fact1638 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic8 _ _ _ fact1642 fact1643 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic61 _ _ _ Shared03.fact211 Shared03.fact204
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(CompactSpace (sp39)) :=
  propLogic120 _ _ _ Shared03.fact211 Shared03.fact196
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(ParacompactSpace (sp39)) :=
  propLogic84 _ _ _ Shared03.fact211 Shared03.fact216
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : T0Space (sp55) :=
  propLogic105 _ _ Shared02.fact330 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : T1Space (sp55) :=
  propLogic105 _ _ Shared02.fact329 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : T2Space (sp55) :=
  propLogic4 _ _ Shared02.fact356 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : T25Space (sp55) :=
  propLogic105 _ _ Shared02.fact355 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic107 _ _ Shared02.fact332 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : RegularSpace (sp55) :=
  propLogic4 _ _ Shared02.fact328 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic107 _ _ Shared02.fact333 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(NormalSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact341 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact342 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic13 _ _ Shared02.fact352 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : TopologyByExample.PathPreconnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : PreconnectedSpace (sp55) :=
  propLogic3 _ _ fact1670 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : TopologyByExample.ArcConnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : LocallyConnectedSpace (sp55) :=
  propLogic4 _ _ Shared02.fact336 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact338
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1674 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  have _h3826 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1676 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h3831 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

private theorem fact1679 : ¬(Subsingleton (sp55)) :=
  propLogic1 _ _ fact1676 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic48 _ _ _ fact1670 fact1679 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact350 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact1681 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic9 _ _ _ fact1671 fact1682 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact1664 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(ZeroDimensionalSpace (sp55)) :=
  have _h3846 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  have _h3849 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact339
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic105 _ _ Shared02.fact343 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(CompactSpace (sp55)) :=
  propLogic32 _ _ Shared02.fact335 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(ParacompactSpace (sp55)) :=
  propLogic13 _ _ Shared02.fact351 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(T0Space (sp68)) :=
  propLogic47 _ _ Shared03.fact175 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(T0Space (sp28)) :=
  propLogic97 _ _ _ fact1691 («conditional_rule.sum-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(T1Space (sp68)) :=
  propLogic1 _ _ fact1691 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(T1Space (sp28)) :=
  propLogic97 _ _ _ fact1693 («conditional_rule.sum-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : LocallyPathConnectedSpace (sp68) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact177
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(T2Space (sp68)) :=
  propLogic10 _ _ _ fact1695 fact1696 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(T2Space (sp28)) :=
  propLogic97 _ _ _ fact1697 («conditional_rule.sum-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(T25Space (sp68)) :=
  propLogic1 _ _ fact1697 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(T25Space (sp28)) :=
  propLogic97 _ _ _ fact1699 («conditional_rule.sum-urysohn» (X := (TopologyByExample.HalfDisc)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  propLogic0 _ _ fact1699 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic97 _ _ _ fact1701 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(RegularSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(NormalSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

private theorem condition1708 : Nonempty (sp68) := by
  have h3895 : Nonempty (sp68) := inferInstance
  exact h3895

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(PreconnectedSpace (sp28)) :=
  have _h3894 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3896 : Nonempty (sp68) := condition1708
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologyByExample.PathPreconnectedSpace (sp28)) :=
  have _h3899 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3900 : Nonempty (sp68) := condition1708
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic0 _ _ fact1710 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : LocallyConnectedSpace (sp68) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact178
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : LocallyConnectedSpace (sp28) :=
  propLogic138 _ _ _ Shared03.fact178 fact1712 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : LocallyPathConnectedSpace (sp28) :=
  propLogic138 _ _ _ Shared03.fact177 fact1695 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic97 _ _ _ fact1696 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic0 _ _ fact1709 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic8 _ _ _ fact1713 fact1710 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  have _h3917 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3918 : Nonempty (sp68) := condition1708
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(DiscreteTopology (sp28)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic61 _ _ _ Shared03.fact175 Shared03.fact170
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic138 _ _ _ Shared03.fact170 fact1727 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(CompactSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(ParacompactSpace (sp28)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : T0Space (sp71) :=
  propLogic138 _ _ _ Shared03.fact182 Shared03.fact533 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(T1Space (sp71)) :=
  propLogic97 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(T2Space (sp71)) :=
  propLogic97 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(T25Space (sp71)) :=
  propLogic97 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic97 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(RegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(NormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(PreconnectedSpace (sp71)) :=
  have _h3965 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3966 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h3969 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3970 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact1742 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : LocallyConnectedSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact178 Shared03.fact545 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : LocallyPathConnectedSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact177 Shared03.fact544
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic97 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact1741 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic8 _ _ _ fact1744 fact1742 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h3985 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h3986 : Nonempty TopologyByExample.KhalimskyLine := condition708
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(DiscreteTopology (sp71)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact170 Shared03.fact537
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(CompactSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(ParacompactSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : T0Space (sp36) :=
  propLogic178 _ _ Shared03.fact291 Shared03.fact291 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : T1Space (sp36) :=
  propLogic178 _ _ Shared03.fact271 Shared03.fact271 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(T2Space (sp36)) :=
  propLogic179 _ _ Shared03.fact267 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(T25Space (sp36)) :=
  propLogic179 _ _ Shared03.fact283 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact284 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(RegularSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact292 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact279 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(NormalSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact275 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact276 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact290 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(PreconnectedSpace (sp36)) :=
  have _h4031 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  have _h4032 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  have _h4035 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  have _h4036 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact1772 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : LocallyConnectedSpace (sp36) :=
  propLogic178 _ _ Shared03.fact288 Shared03.fact288 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : LocallyPathConnectedSpace (sp36) :=
  propLogic178 _ _ Shared03.fact285 Shared03.fact285 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact277 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic0 _ _ fact1771 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact286 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic12 _ _ _ fact1762 fact1778 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h4053 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  have _h4054 : Nonempty TopologyByExample.HewittStarDoubledCircle := condition275
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact293 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact295 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact296 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact294 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(DiscreteTopology (sp36)) :=
  propLogic179 _ _ Shared03.fact282 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact268 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact269 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic178 _ _ Shared03.fact281 Shared03.fact281 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(CompactSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact266 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(ParacompactSpace (sp36)) :=
  propLogic179 _ _ Shared03.fact265 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(T0Space (sp69)) :=
  propLogic47 _ _ Shared03.fact175 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(T1Space (sp69)) :=
  propLogic1 _ _ fact1791 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact153
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic24 _ _ Shared03.fact175 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(T2Space (sp69)) :=
  propLogic10 _ _ _ fact1793 fact1794 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(T25Space (sp69)) :=
  propLogic1 _ _ fact1795 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic0 _ _ fact1796 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(RegularSpace (sp69)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact162
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact168
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(NormalSpace (sp69)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact166
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact167
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact180
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : PreconnectedSpace (sp69) :=
  propLogic61 _ _ _ Shared03.fact175 Shared03.fact169
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : LocallyConnectedSpace (sp69) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact178
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : LocallyPathConnectedSpace (sp69) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact177
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic24 _ _ Shared03.fact175 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact1807 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic0 _ _ fact1810 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact1795 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic47 _ _ Shared03.fact175 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic0 _ _ fact1791 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp69)))

private theorem fact1815 : ¬(WeaklyLocallyCompactSpace (sp69)) :=
  propLogic84 _ _ _ Shared03.fact175 fact944
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact1815 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic0 _ _ fact1798 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic0 _ _ fact1817 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic61 _ _ _ Shared03.fact175 Shared03.fact170
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(CompactSpace (sp69)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact160
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(ParacompactSpace (sp69)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact179
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(RegularSpace (sp68)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact162
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(CompletelyRegularSpace (sp68)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact168
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(NormalSpace (sp68)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact166
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(CompletelyNormalSpace (sp68)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact167
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact180
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : PreconnectedSpace (sp68) :=
  propLogic61 _ _ _ Shared03.fact175 Shared03.fact169
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic81 _ _ _ Shared03.fact175 Shared03.fact153
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : TopologyByExample.ArcConnectedSpace (sp68) :=
  propLogic61 _ _ _ Shared03.fact175 Shared03.fact154
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic24 _ _ Shared03.fact175 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1830 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic47 _ _ Shared03.fact175
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic0 _ _ fact1833 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic1 _ _ fact1697 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic47 _ _ Shared03.fact175 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic0 _ _ fact1691 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp68)))

private theorem fact1838 : ¬(WeaklyLocallyCompactSpace (sp68)) :=
  propLogic84 _ _ _ Shared03.fact175 fact944
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(DiscreteTopology (sp68)) :=
  propLogic0 _ _ fact1838 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic0 _ _ fact1822 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic0 _ _ fact1840 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(CompactSpace (sp68)) :=
  propLogic120 _ _ _ Shared03.fact175 Shared03.fact160
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(ParacompactSpace (sp68)) :=
  propLogic84 _ _ _ Shared03.fact175 Shared03.fact179
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : T0Space (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact182 Shared03.fact861
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(T1Space (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact862
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(T2Space (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact863
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(T25Space (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact867
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(RegularSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(NormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact169 Shared03.fact845
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact153 Shared03.fact857
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact154 Shared03.fact840
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : LocallyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact178 Shared03.fact852
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : LocallyPathConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact177 Shared03.fact853
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic8 _ _ _ fact1855 fact1860 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic8 _ _ _ fact1857 fact1860 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(DiscreteTopology (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact170 Shared03.fact847
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(CompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(ParacompactSpace (sp3)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared03.fact850 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : T0Space (sp4) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared00.fact133 Shared03.fact861
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(T1Space (sp4)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact862
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(T2Space (sp4)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact863
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(T25Space (sp4)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact867
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(RegularSpace (sp4)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact859
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact844
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : NormalSpace (sp4) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact469 Shared03.fact855
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact843
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : PreconnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact439 Shared03.fact845
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact438 Shared03.fact857
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact1220 Shared03.fact840
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : LocallyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact420 Shared03.fact852
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : LocallyPathConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact419 Shared03.fact853
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic62 _ _ Shared03.fact293 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.HewittStarDoubledCircle)))

private theorem condition1891 : Nontrivial TopologyByExample.LongLine := by
  have h4277 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h4277

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h4278 : Nontrivial TopologyByExample.LongLine := condition1891
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact439 Shared03.fact845
    fact1890 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact1892 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(DiscreteTopology (sp4)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact449 Shared03.fact847
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(CompactSpace (sp4)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(ParacompactSpace (sp4)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact850 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(T0Space (sp78)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(T1Space (sp78)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(T2Space (sp78)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(T25Space (sp78)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(RegularSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(CompletelyRegularSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(NormalSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(CompletelyNormalSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(PerfectlyNormalSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(PreconnectedSpace (sp78)) :=
  have _h4327 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4328 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.PathPreconnectedSpace (sp78)) :=
  have _h4331 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4332 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic0 _ _ fact1917 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : LocallyConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared01.fact209 Shared03.fact178 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : LocallyPathConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared01.fact210 Shared03.fact177
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : TopologyByExample.LocallyArcConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared01.fact205 Shared03.fact176
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic0 _ _ fact1916 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp78)))

private theorem fact1923 : ¬(TopologyByExample.HasCountableDispersionSet (sp78)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact1923 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  have _h4349 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4350 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(TotallyDisconnectedSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(ZeroDimensionalSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(DiscreteTopology (sp78)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic137 _ _ _ Shared01.fact190 Shared03.fact170
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(CompactSpace (sp78)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(ParacompactSpace (sp78)) :=
  propLogic93 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : T0Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact182 Shared01.fact755 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(T1Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact764 («conditional_rule.sum-t1» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(T2Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact765 («conditional_rule.sum-t2» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(T25Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact769 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact754 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(RegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(NormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

private theorem condition1947 : Nonempty TopologyByExample.OverlappingInterval := by
  have h4396 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h4396

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(PreconnectedSpace (sp62)) :=
  have _h4395 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4397 : Nonempty TopologyByExample.OverlappingInterval := condition1947
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h4400 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4401 : Nonempty TopologyByExample.OverlappingInterval := condition1947
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact1949 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : LocallyConnectedSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact178 Shared01.fact759 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : LocallyPathConnectedSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact177 Shared01.fact760
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : TopologyByExample.LocallyArcConnectedSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact176 Shared01.fact730
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact1948 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic8 _ _ _ fact1951 fact1949 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h4416 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4417 : Nonempty TopologyByExample.OverlappingInterval := condition1947
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(DiscreteTopology (sp62)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact170 Shared01.fact750
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(CompactSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(ParacompactSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : T0Space (sp77) :=
  propLogic178 _ _ Shared03.fact182 Shared03.fact182 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : T1Space (sp77) :=
  propLogic178 _ _ Shared03.fact173 Shared03.fact173 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : T2Space (sp77) :=
  propLogic178 _ _ Shared03.fact152 Shared03.fact152 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : T25Space (sp77) :=
  propLogic178 _ _ Shared03.fact151 Shared03.fact151 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : TopologyByExample.FunctionallyHausdorffSpace (sp77) :=
  propLogic178 _ _ Shared03.fact150 Shared03.fact150 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(RegularSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(CompletelyRegularSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(NormalSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(CompletelyNormalSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(PreconnectedSpace (sp77)) :=
  have _h4462 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4463 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h4466 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4467 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact1979 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : LocallyConnectedSpace (sp77) :=
  propLogic178 _ _ Shared03.fact178 Shared03.fact178 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : LocallyPathConnectedSpace (sp77) :=
  propLogic178 _ _ Shared03.fact177 Shared03.fact177 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : TopologyByExample.LocallyArcConnectedSpace (sp77) :=
  propLogic178 _ _ Shared03.fact176 Shared03.fact176 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact1978 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic12 _ _ _ fact1969 fact1985 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h4484 : Nonempty TopologyByExample.HalfDisc := condition401
  have _h4485 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(DiscreteTopology (sp77)) :=
  propLogic179 _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic178 _ _ Shared03.fact170 Shared03.fact170 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(CompactSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(ParacompactSpace (sp77)) :=
  propLogic179 _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(T0Space (sp38)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(T1Space (sp38)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(T2Space (sp38)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(T25Space (sp38)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : RegularSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space
    := TopologyByExample.HewittCondensedBernsteinNiemytzki.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : RegularSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact821 fact2003 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : T2Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    TopologyByExample.HewittCondensedBernsteinNiemytzki.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : T1Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic3 _ _ fact2005 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : T0Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic3 _ _ fact2006 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    TopologyByExample.HewittCondensedBernsteinNiemytzki.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(Subsingleton
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
    TopologyByExample.HewittCondensedBernsteinNiemytzki.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic12 _ _ _ fact2008 fact2009 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(CompletelyRegularSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic38 _ _ _ fact2007 fact2010 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic93 _ _ _ fact2011 («conditional_rule.sum-completely-regular» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem fact2013 : R0Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic3 _ _ fact2003 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(PreirreducibleSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic38 _ _ _ fact2005 fact2009 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem fact2015 : ¬(IndiscreteTopology
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic1 _ _ fact2014 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem fact2016 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic10 _ _ _ fact2013 fact2015 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(NormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic8 _ _ _ fact2008 fact2016 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(NormalSpace (sp38)) :=
  propLogic93 _ _ _ fact2017 («conditional_rule.sum-normal» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(CompletelyNormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic0 _ _ fact2017 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic93 _ _ _ fact2019 («conditional_rule.sum-completely-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(PerfectlyNormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic1 _ _ fact2019 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic93 _ _ _ fact2021 («conditional_rule.sum-perfectly-normal» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2023 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space
    := by
  have h4551 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := inferInstance
  exact h4551

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(PreconnectedSpace (sp38)) :=
  have _h4550 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4552 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h4555 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4556 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact2025 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : LocallyPathConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    TopologyByExample.HewittCondensedBernsteinNiemytzki.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : LocallyConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic3 _ _ fact2027 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : LocallyConnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared01.fact209 fact2028 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : LocallyPathConnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared01.fact210 fact2027 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic49 _ _ _ fact2005 fact2027 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : TopologyByExample.LocallyArcConnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared01.fact205 fact2031 («conditional_rule.sum-locally-arc-connected» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2024 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

private theorem fact2034 : ¬(TopologyByExample.HasCountableDispersionSet (sp38)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2034 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h4577 : Nonempty (ℝ × WithTopology Bool ⊤) := condition433
  have _h4578 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(DiscreteTopology (sp38)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    TopologyByExample.HewittCondensedBernsteinNiemytzki.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic137 _ _ _ Shared01.fact190 fact2045 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(CompactSpace (sp38)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(ParacompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic39 _ _ _ fact2005 fact2017 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(ParacompactSpace (sp38)) :=
  propLogic93 _ _ _ fact2048 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : T0Space (sp12) :=
  propLogic178 _ _ fact2007 fact2007 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : T1Space (sp12) :=
  propLogic178 _ _ fact2006 fact2006 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : T2Space (sp12) :=
  propLogic178 _ _ fact2005 fact2005 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : T25Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic36 _ _ _ fact2007 fact2003 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : T25Space (sp12) :=
  propLogic178 _ _ fact2053 fact2053 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic179 _ _ fact2010 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : RegularSpace (sp12) :=
  propLogic178 _ _ fact2003 fact2003 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic179 _ _ fact2011 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(NormalSpace (sp12)) :=
  propLogic179 _ _ fact2017 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic179 _ _ fact2019 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic179 _ _ fact2021 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(PreconnectedSpace (sp12)) :=
  have _h4627 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h4628 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  have _h4631 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h4632 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic0 _ _ fact2062 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : LocallyConnectedSpace (sp12) :=
  propLogic178 _ _ fact2028 fact2028 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : LocallyPathConnectedSpace (sp12) :=
  propLogic178 _ _ fact2027 fact2027 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : TopologyByExample.LocallyArcConnectedSpace (sp12) :=
  propLogic178 _ _ fact2031 fact2031 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic0 _ _ fact2061 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : PreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic3 _ _ fact2008 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(DiscreteTopology
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic66 _ _ _ fact2068 fact2009 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic10 _ _ _ fact2027 fact2069 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic179 _ _ fact2070 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic12 _ _ _ fact2051 fact2071 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  have _h4655 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h4656 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(TotallyDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic9 _ _ _ fact2068 fact2009 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic179 _ _ fact2074 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(TotallySeparatedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic1 _ _ fact2010 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic179 _ _ fact2076 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(ZeroDimensionalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic48 _ _ _ fact2007 fact2076 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic179 _ _ fact2078 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic8 _ _ _ fact2006 fact2074 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic179 _ _ fact2080 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(DiscreteTopology (sp12)) :=
  propLogic179 _ _ fact2069 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem fact2083 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic1 _ _ fact2010 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic0 _ _ fact2083 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic179 _ _ fact2084 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic0 _ _ fact2084 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic179 _ _ fact2086 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic178 _ _ fact2045 fact2045 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem fact2089 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic27 _ _ _ fact2003 fact2011 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(CompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic0 _ _ fact2089 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(CompactSpace (sp12)) :=
  propLogic179 _ _ fact2090 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(ParacompactSpace (sp12)) :=
  propLogic179 _ _ fact2048 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : T0Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact182 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(T1Space (sp27)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(T2Space (sp27)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared01.fact765
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(T25Space (sp27)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(RegularSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact162
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(NormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact166
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : PreconnectedSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact169 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact153 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : TopologyByExample.ArcConnectedSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact154 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : LocallyConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact178 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : LocallyPathConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact177 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : TopologyByExample.LocallyArcConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact176 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic8 _ _ _ fact2104 fact2109 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic8 _ _ _ fact2106 fact2109 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(DiscreteTopology (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact170 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(CompactSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(ParacompactSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 Shared01.fact757 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : T0Space (sp37) :=
  propLogic105 _ _ fact2007 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : T1Space (sp37) :=
  propLogic105 _ _ fact2006 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : T2Space (sp37) :=
  propLogic4 _ _ fact2005 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : T25Space (sp37) :=
  propLogic105 _ _ fact2053 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic107 _ _ fact2010 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : RegularSpace (sp37) :=
  propLogic4 _ _ fact2003 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic107 _ _ fact2011 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(NormalSpace (sp37)) :=
  propLogic32 _ _ fact2017 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic32 _ _ fact2019 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic13 _ _ fact2021 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : TopologyByExample.PathPreconnectedSpace (sp37) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : PreconnectedSpace (sp37) :=
  propLogic3 _ _ fact2133 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : TopologyByExample.ArcConnectedSpace (sp37) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : LocallyConnectedSpace (sp37) :=
  propLogic4 _ _ fact2028 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : LocallyPathConnectedSpace (sp37) :=
  propLogic18 _ _ fact2027 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : TopologyByExample.LocallyArcConnectedSpace (sp37) :=
  propLogic18 _ _ fact2031 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  have _h4789 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact2139 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h4794 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic32 _ _ fact2084 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(DiscreteTopology (sp37)) :=
  propLogic0 _ _ fact2142 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic10 _ _ _ fact2137 fact2143 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic9 _ _ _ fact2134 fact2143 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic1 _ _ fact2127 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(ZeroDimensionalSpace (sp37)) :=
  have _h4807 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  have _h4810 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic32 _ _ fact2086 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic105 _ _ fact2045 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(CompactSpace (sp37)) :=
  propLogic32 _ _ fact2090 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(ParacompactSpace (sp37)) :=
  propLogic13 _ _ fact2048 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : T0Space (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact839 Shared03.fact741
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : T1Space (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact799 Shared03.fact735
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : T2Space (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact798 Shared03.fact734
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(T25Space (sp26)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(RegularSpace (sp26)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(NormalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : PreconnectedSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact820 Shared01.fact261
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic111 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(LocallyConnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

private theorem condition2169 : Nontrivial TopologyByExample.HewittCondensedComb := by
  have h4853 : Nontrivial TopologyByExample.HewittCondensedComb := inferInstance
  exact h4853

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h4854 : Nontrivial TopologyByExample.HewittCondensedComb := condition2169
  propLogic110 _ _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared02.fact820 Shared01.fact261
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact2170 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : TopologyByExample.StronglyConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact494 Shared03.fact720
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(DiscreteTopology (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact481 Shared01.fact262
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(CompactSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(ParacompactSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact737 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : T0Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact330 Shared03.fact741
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : T1Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact329 Shared03.fact735
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : T2Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact356 Shared03.fact734
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : T25Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact355 Shared01.fact274
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : RegularSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact328 Shared03.fact721
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact337 Shared01.fact261
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(LocallyConnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h4915 : Nontrivial TopologyByExample.HewittCondensedComb := condition2169
  propLogic69 _ _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact337 Shared01.fact261
    Shared02.fact347 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact2200 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact331 Shared03.fact720
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact343 Shared01.fact262
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(ParacompactSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact737 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : T0Space (sp54) :=
  propLogic5 _ _ _ Shared03.fact741 Shared02.fact538 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(T1Space (sp54)) :=
  have _h4946 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4947 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic97 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(T2Space (sp54)) :=
  have _h4950 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4951 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic97 _ _ _ Shared02.fact550 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(T25Space (sp54)) :=
  have _h4954 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4955 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic97 _ _ _ Shared02.fact554 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  have _h4958 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4959 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared03.fact743 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(RegularSpace (sp54)) :=
  have _h4962 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4963 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic97 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(CompletelyRegularSpace (sp54)) :=
  have _h4966 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4967 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared03.fact744 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(NormalSpace (sp54)) :=
  have _h4970 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic28 _ _ Shared03.fact727 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(CompletelyNormalSpace (sp54)) :=
  have _h4973 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic28 _ _ Shared01.fact260 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(PerfectlyNormalSpace (sp54)) :=
  have _h4976 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic28 _ _ Shared01.fact270 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : PreconnectedSpace (sp54) :=
  propLogic5 _ _ _ Shared01.fact261 Shared02.fact530 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.IntegerBroom)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05
