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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
import LeanPool.TopologyByExample.Spaces.CWCompactLandmarks
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DispersionTailOnePointNat
public import LeanPool.TopologyByExample.Spaces.DispersionTailSolomonScattered
public import LeanPool.TopologyByExample.Spaces.DoubleArrow
public import LeanPool.TopologyByExample.Spaces.DoubledBridgePoint
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.EverywhereDoubledLine
public import LeanPool.TopologyByExample.Spaces.FiniteSupportSequences
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.FreeUltrafilterTopology
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NonHausdorffBiconnectedAndDispersion
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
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
import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.ComplementTopologyDispersion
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
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledArcs
import LeanPool.TopologyByExample.Theorems.EverywhereDoubledMetacompact
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
public import LeanPool.TopologyByExample.Theorems.FortSpaces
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
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessCone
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

private theorem fact1040 : ¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  have _h2137 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2138 : Nonempty TopologyByExample.LongLine := condition1037
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  have _h2140 : Nonempty unitInterval := condition1013
  have _h2141 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1040 («conditional_rule.product-path-connected» (X := (unitInterval)) (Y :=
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1041 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact209 Shared03.fact420 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : LocallyConnectedSpace (sp43) :=
  propLogic49 _ _ _ Shared01.fact1109 fact1043 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact210 Shared03.fact419
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : LocallyPathConnectedSpace (sp43) :=
  propLogic49 _ _ _ Shared01.fact1110 fact1045 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact205 Shared03.fact418
    («conditional_rule.sum-locally-arc-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : TopologyByExample.LocallyArcConnectedSpace (sp43) :=
  propLogic49 _ _ _ Shared01.fact1081 fact1047 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (unitInterval)) (Y := ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(Subsingleton ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic1 _ _ fact1049 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic194 _ _ _ Shared01.fact1117 fact1050
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (unitInterval)) (Y := ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1051 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  have _h2167 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2168 : Nonempty TopologyByExample.LongLine := condition1037
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h2170 : Nonempty unitInterval := condition1013
  have _h2171 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1053 («conditional_rule.product-strongly-connected» (X := (unitInterval))
    (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  have _h2176 : Nonempty unitInterval := condition1013
  have _h2177 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1055 («conditional_rule.product-totally-path-disconnected» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TotallyDisconnectedSpace (sp43)) :=
  have _h2182 : Nonempty unitInterval := condition1013
  have _h2183 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1057 («conditional_rule.product-totally-disconnected» (X := (unitInterval))
    (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1059 : ¬(TotallySeparatedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(TotallySeparatedSpace (sp43)) :=
  have _h2188 : Nonempty unitInterval := condition1013
  have _h2189 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1059 («conditional_rule.product-totally-separated» (X := (unitInterval)) (Y
    := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1061 : ¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(ZeroDimensionalSpace (sp43)) :=
  have _h2194 : Nonempty unitInterval := condition1013
  have _h2195 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1061 («conditional_rule.product-zero-dimensional» (X := (unitInterval)) (Y
    := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1063 : ¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  have _h2200 : Nonempty unitInterval := condition1013
  have _h2201 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1063 («conditional_rule.product-scattered» (X := (unitInterval)) (Y := ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(DiscreteTopology (sp43)) :=
  have _h2204 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic28 _ _ Shared01.fact1083 («conditional_rule.product-discrete-first-factor» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1066 : ¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  have _h2209 : Nonempty unitInterval := condition1013
  have _h2210 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1066 («conditional_rule.product-metrizable» (X := (unitInterval)) (Y := ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1068 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  have _h2215 : Nonempty unitInterval := condition1013
  have _h2216 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1068 («conditional_rule.product-completely-metrizable» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1070 : TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact190 Shared03.fact449
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic95 _ _ _ _ _ Shared01.fact1085 fact1070
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (unitInterval)) (Y :=
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1072 : ¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(CompactSpace (sp43)) :=
  have _h2225 : Nonempty unitInterval := condition1013
  have _h2226 : Nonempty ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1016
  propLogic93 _ _ _ fact1072 («conditional_rule.product-compact» (X := (unitInterval)) (Y := ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact1074 : ¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic93 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(ParacompactSpace (sp43)) :=
  have _h2231 : Nonempty unitInterval := condition1013
  propLogic28 _ _ fact1074 («conditional_rule.product-paracompact-second-factor» (X :=
    (unitInterval)) (Y := ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(T0Space (sp9)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact807
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(T1Space (sp9)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact808
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(T2Space (sp9)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact809
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(T25Space (sp9)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(RegularSpace (sp9)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : NormalSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact469 Shared00.fact797
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : CompletelyNormalSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact430 Shared00.fact775
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : PreconnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact439 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact438 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : TopologyByExample.ArcConnectedSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact1220 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : LocallyConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact420 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : LocallyPathConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact419 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : TopologyByExample.LocallyArcConnectedSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact418 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

private theorem condition1092 : Nontrivial TopologyByExample.LongLine := by
  have h2266 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2266

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h2267 : Nontrivial TopologyByExample.LongLine := condition1092
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact439 Shared00.fact777
    Shared00.fact786 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact1093 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(DiscreteTopology (sp9)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact449 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(CompactSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(ParacompactSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact782 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : T0Space (sp24) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared02.fact839 Shared03.fact118
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : T1Space (sp24) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared02.fact799 Shared03.fact106
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(T2Space (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(T25Space (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(RegularSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(NormalSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : PreconnectedSpace (sp24) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared02.fact820 Shared03.fact102
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologyByExample.PathPreconnectedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h2328 : Nontrivial TopologyByExample.DispersionCantorChain := condition423
  propLogic110 _ _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared02.fact820 Shared03.fact102
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1123 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : TopologyByExample.StronglyConnectedSpace (sp24) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared01.fact494 Shared03.fact91
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : TopologyByExample.TotallyPathDisconnectedSpace (sp24) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared02.fact800 Shared03.fact113
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(DiscreteTopology (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionCantorChain :=
  propLogic3 _ _ Shared03.fact99 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared01.fact481 fact1134
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(CompactSpace (sp24)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(ParacompactSpace (sp24)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact108 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : TopologyByExample.BiconnectedSpace (sp60) :=
    TopologyByExample.UltrafilterTopology.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : PreconnectedSpace (sp60) :=
  propLogic4 _ _ fact1138 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(Subsingleton (sp60)) :=
  propLogic1 _ _ fact982 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  propLogic2 _ _ _ fact981 fact1140 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic12 _ _ _ fact960 fact1140 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic9 _ _ _ fact1138 fact982 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
    TopologyByExample.UltrafilterTopology.not_hasDispersionPoint Filter.hyperfilter_le_cofinite

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic9 _ _ _ fact1139 fact982 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic1 _ _ fact940 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic48 _ _ _ fact934 fact1146 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic8 _ _ _ fact933 fact1145 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : T0Space (sp52) :=
  propLogic138 _ _ _ Shared03.fact144 Shared03.fact998 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : T1Space (sp52) :=
  propLogic138 _ _ _ Shared03.fact133 Shared03.fact993 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : T2Space (sp52) :=
  propLogic138 _ _ _ Shared03.fact130 Shared03.fact954 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : T25Space (sp52) :=
  propLogic138 _ _ _ Shared03.fact147 Shared03.fact1002 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : TopologyByExample.FunctionallyHausdorffSpace (sp52) :=
  propLogic138 _ _ _ Shared03.fact140 Shared03.fact978
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : RegularSpace (sp52) :=
  propLogic138 _ _ _ Shared03.fact141 Shared03.fact991 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic97 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(NormalSpace (sp52)) :=
  propLogic97 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic97 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic97 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(PreconnectedSpace (sp52)) :=
  have _h2397 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2398 : Nonempty TopologyByExample.Mysior := condition765
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h2401 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2402 : Nonempty TopologyByExample.Mysior := condition765
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact1160 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(LocallyConnectedSpace (sp52)) :=
  propLogic100 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic100 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic100 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1159 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1165 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h2417 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2418 : Nonempty TopologyByExample.Mysior := condition765
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : TopologyByExample.TotallyPathDisconnectedSpace (sp52) :=
  propLogic138 _ _ _ Shared03.fact145 Shared03.fact952
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : TotallyDisconnectedSpace (sp52) :=
  propLogic138 _ _ _ Shared03.fact132 Shared03.fact951 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic100 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic100 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic100 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(DiscreteTopology (sp52)) :=
  propLogic100 _ _ _ fact651 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic97 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic97 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic138 _ _ _ Shared03.fact138 Shared03.fact969
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(CompactSpace (sp52)) :=
  propLogic100 _ _ _ fact671 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(ParacompactSpace (sp52)) :=
  propLogic97 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : T0Space (sp46) :=
  propLogic138 _ _ _ Shared03.fact144 Shared02.fact637 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : T1Space (sp46) :=
  propLogic138 _ _ _ Shared03.fact133 Shared02.fact645 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : T2Space (sp46) :=
  propLogic138 _ _ _ Shared03.fact130 Shared02.fact630 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : T25Space (sp46) :=
  propLogic138 _ _ _ Shared03.fact147 Shared02.fact649 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : TopologyByExample.FunctionallyHausdorffSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact140 Shared02.fact638
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : RegularSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact141 Shared02.fact644 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : CompletelyRegularSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact135 Shared02.fact625 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(NormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

private theorem condition1189 : Nonempty TopologyByExample.MADPsiSpace := by
  have h2464 : Nonempty TopologyByExample.MADPsiSpace := inferInstance
  exact h2464

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(PreconnectedSpace (sp46)) :=
  have _h2463 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2465 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h2468 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2469 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1191 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic100 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic100 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic100 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1190 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1196 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h2484 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2485 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : TopologyByExample.TotallyPathDisconnectedSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact145 Shared02.fact647
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : TotallyDisconnectedSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact132 Shared02.fact646 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic100 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic100 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic100 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(DiscreteTopology (sp46)) :=
  propLogic100 _ _ _ fact651 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact619 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact620 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic138 _ _ _ Shared03.fact138 Shared02.fact621
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(CompactSpace (sp46)) :=
  propLogic100 _ _ _ fact671 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(ParacompactSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : CompletelyNormalSpace (sp49) :=
  propLogic138 _ _ _ Shared03.fact128 Shared03.fact1156 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

private theorem condition1211 : Nonempty TopologyByExample.OmegaOne := by
  have h2513 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h2513

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(PreconnectedSpace (sp49)) :=
  have _h2512 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2514 : Nonempty TopologyByExample.OmegaOne := condition1211
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h2517 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2518 : Nonempty TopologyByExample.OmegaOne := condition1211
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(LocallyConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1212 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1218 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h2533 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h2534 : Nonempty TopologyByExample.OmegaOne := condition1211
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic100 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(DiscreteTopology (sp49)) :=
  propLogic100 _ _ _ fact651 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(CompactSpace (sp49)) :=
  propLogic100 _ _ _ fact671 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (TopologyByExample.OmegaOne)))

private theorem fact1224 : TopologyByExample.HasClosedPoint TopologyByExample.DispersionTailNat :=
    TopologyByExample.DispersionTailNat.hasClosedPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ fact1224 Shared03.fact539 fact810 Shared03.fact533
    («conditional_rule.wedge-t0» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(T1Space (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact819 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(T2Space (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact821 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(T25Space (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact823 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact826
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.DispersionTailNat))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(RegularSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact829 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact832
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(NormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact835 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact837
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact839
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ fact1224 Shared03.fact539 fact814 Shared03.fact524
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact816 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact817 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact844
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact846
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.DispersionTailNat))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact846 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact1240
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.DispersionTailNat)) (Y
    := (TopologyByExample.KhalimskyLine)))

private theorem condition1242 : Nontrivial TopologyByExample.DispersionTailNat := by
  have h2577 : Nontrivial TopologyByExample.DispersionTailNat := inferInstance
  exact h2577

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h2578 : Nontrivial TopologyByExample.DispersionTailNat := condition1242
  propLogic69 _ _ _ _ _ _ fact1224 Shared03.fact539 fact814 Shared03.fact524 Shared03.fact540
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.DispersionTailNat)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact1243 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : TopologyByExample.StronglyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ fact1224 Shared03.fact539 fact825 Shared03.fact526
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact819 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact1246
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(DiscreteTopology TopologyByExample.DispersionTailNat) :=
  propLogic0 _ _ fact859 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TotallyDisconnectedSpace TopologyByExample.DispersionTailNat) :=
  propLogic9 _ _ _ fact814 fact1248 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact1249
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.DispersionTailNat)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TotallySeparatedSpace TopologyByExample.DispersionTailNat) :=
  propLogic1 _ _ fact1249 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact1251
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(ZeroDimensionalSpace TopologyByExample.DispersionTailNat) :=
  propLogic9 _ _ _ fact814 fact831 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact1253
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : TopologyByExample.ScatteredSpace (sp25) :=
  propLogic72 _ _ _ _ _ fact1224 Shared03.fact539 fact809 Shared03.fact516
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.DispersionTailNat)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact1248 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact859 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact862
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.DispersionTailNat)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic70 _ _ _ _ _ fact1224 Shared03.fact539 fact864 Shared03.fact537
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.DispersionTailNat)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(CompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ fact1224 Shared03.fact539 fact866 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(ParacompactSpace (sp25)) :=
  propLogic73 _ _ _ _ _ fact1224 Shared03.fact539 fact858 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.DispersionTailNat)) (Y := (TopologyByExample.KhalimskyLine)))

private theorem fact1262 : TopologyByExample.ScatteredSpace
    TopologyByExample.SolomonVariantDouble.Space :=
    TopologyByExample.SolomonVariantDouble.scatteredSpace

private theorem fact1263 : T0Space TopologyByExample.SolomonVariantDouble.Space :=
  propLogic4 _ _ fact1262 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : T0Space (sp42) :=
  propLogic138 _ _ _ Shared03.fact998 fact1263 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1265 : T2Space TopologyByExample.SolomonVariantDouble.Space := inferInstance

private theorem fact1266 : T1Space TopologyByExample.SolomonVariantDouble.Space :=
  propLogic3 _ _ fact1265 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : T1Space (sp42) :=
  propLogic138 _ _ _ Shared03.fact993 fact1266 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : T2Space (sp42) :=
  propLogic138 _ _ _ Shared03.fact954 fact1265 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1269 : CompletelyRegularSpace TopologyByExample.SolomonVariantDouble.Space :=
    inferInstance

private theorem fact1270 : RegularSpace TopologyByExample.SolomonVariantDouble.Space :=
  propLogic4 _ _ fact1269 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1271 : T25Space TopologyByExample.SolomonVariantDouble.Space :=
  propLogic36 _ _ _ fact1263 fact1270 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : T25Space (sp42) :=
  propLogic138 _ _ _ Shared03.fact1002 fact1271 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1273 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SolomonVariantDouble.Space :=
  propLogic6 _ _ _ fact1269 fact1263 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : TopologyByExample.FunctionallyHausdorffSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact978 fact1273 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : RegularSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact991 fact1270 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(NormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem condition1280 : Nonempty TopologyByExample.SolomonVariantDouble.Space := by
  have h2648 : Nonempty TopologyByExample.SolomonVariantDouble.Space := inferInstance
  exact h2648

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(PreconnectedSpace (sp42)) :=
  have _h2647 : Nonempty TopologyByExample.Mysior := condition765
  have _h2649 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h2652 : Nonempty TopologyByExample.Mysior := condition765
  have _h2653 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact1282 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

private theorem fact1284 : TotallyDisconnectedSpace TopologyByExample.SolomonVariantDouble.Space :=
  propLogic41 _ _ _ fact1262 fact1266 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1285 : ¬(TotallySeparatedSpace TopologyByExample.SolomonVariantDouble.Space)
    := TopologyByExample.SolomonVariantDouble.not_totallySeparatedSpace

private theorem fact1286 : ¬(ExtremallyDisconnected TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic8 _ _ _ fact1265 fact1285 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-t2-implies-totally-separated» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1287 : ¬(DiscreteTopology TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic0 _ _ fact1286 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X
    := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1288 : ¬(LocallyConnectedSpace TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic39 _ _ _ fact1284 fact1287 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact1288 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1290 : ¬(LocallyPathConnectedSpace
    TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic1 _ _ fact1288 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact1290 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1292 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic39 _ _ _ fact1262 fact1287 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic97 _ _ _ fact1292 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic0 _ _ fact1281 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact1294 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h2680 : Nonempty TopologyByExample.Mysior := condition765
  have _h2681 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1297 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SolomonVariantDouble.Space :=
  propLogic4 _ _ fact1284 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.TotallyPathDisconnectedSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact952 fact1297 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : TotallyDisconnectedSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact951 fact1284 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic97 _ _ _ fact1285 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1301 : ¬(ZeroDimensionalSpace TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic48 _ _ _ fact1263 fact1285 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic97 _ _ _ fact1301 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : TopologyByExample.ScatteredSpace (sp42) :=
  propLogic138 _ _ _ Shared00.fact700 fact1262 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(DiscreteTopology (sp42)) :=
  propLogic97 _ _ _ fact1287 («conditional_rule.sum-discrete» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1305 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic12 _ _ _ fact1262 fact1301 (fun _ _ ↦
    «conditional_rule.scattered-metrizable-implies-zero-dimensional» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic97 _ _ _ fact1305 («conditional_rule.sum-metrizable» (X := (TopologyByExample.Mysior))
    (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1307 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic0 _ _ fact1305 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic97 _ _ _ fact1307 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1309 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SolomonVariantDouble.Space :=
    TopologyByExample.SolomonVariantDouble.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic138 _ _ _ Shared03.fact969 fact1309 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1311 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic92 _ _ _ _ fact1265 fact1284 fact1301 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1312 : ¬(CompactSpace TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic0 _ _ fact1311 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(CompactSpace (sp42)) :=
  propLogic97 _ _ _ fact1312 («conditional_rule.sum-compact» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.SolomonVariantDouble.Space)))

private theorem fact1314 : ¬(ParacompactSpace TopologyByExample.SolomonVariantDouble.Space) :=
  propLogic145 _ _ _ _ fact1265 fact1262 fact1301 (fun _ _ _ ↦
    «conditional_rule.paracompact-t2-scattered-implies-zero-dimensional» (X :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(ParacompactSpace (sp42)) :=
  propLogic97 _ _ _ fact1314 («conditional_rule.sum-paracompact» (X := (TopologyByExample.Mysior))
    (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : T0Space (sp34) :=
  propLogic138 _ _ _ Shared02.fact637 fact1263 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : T1Space (sp34) :=
  propLogic138 _ _ _ Shared02.fact645 fact1266 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : T2Space (sp34) :=
  propLogic138 _ _ _ Shared02.fact630 fact1265 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : T25Space (sp34) :=
  propLogic138 _ _ _ Shared02.fact649 fact1271 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : TopologyByExample.FunctionallyHausdorffSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact638 fact1273 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : RegularSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact644 fact1270 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : CompletelyRegularSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact625 fact1269 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(NormalSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(PreconnectedSpace (sp34)) :=
  have _h2740 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  have _h2741 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h2744 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  have _h2745 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact1327 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic97 _ _ _ fact1288 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic97 _ _ _ fact1290 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic97 _ _ _ fact1292 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact1326 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact1332 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h2760 : Nonempty TopologyByExample.MADPsiSpace := condition1189
  have _h2761 : Nonempty TopologyByExample.SolomonVariantDouble.Space := condition1280
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : TopologyByExample.TotallyPathDisconnectedSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact647 fact1297 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : TotallyDisconnectedSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact646 fact1284 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic97 _ _ _ fact1285 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic97 _ _ _ fact1301 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : TopologyByExample.ScatteredSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact636 fact1262 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(DiscreteTopology (sp34)) :=
  propLogic97 _ _ _ fact1287 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic97 _ _ _ fact1305 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic97 _ _ _ fact1307 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic138 _ _ _ Shared02.fact621 fact1309 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(CompactSpace (sp34)) :=
  propLogic97 _ _ _ fact1312 («conditional_rule.sum-compact» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(ParacompactSpace (sp34)) :=
  propLogic97 _ _ _ fact1314 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariantDouble.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(T0Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(T1Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(T2Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(T25Space (sp59)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(RegularSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact526 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact527 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : NormalSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact220 Shared02.fact544 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact524 («conditional_rule.sum-completely-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact546 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

private theorem condition1356 : Nonempty TopologyByExample.IntegerBroom := by
  have h2807 : Nonempty TopologyByExample.IntegerBroom := inferInstance
  exact h2807

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(PreconnectedSpace (sp59)) :=
  have _h2806 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2808 : Nonempty TopologyByExample.IntegerBroom := condition1356
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h2811 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2812 : Nonempty TopologyByExample.IntegerBroom := condition1356
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1358 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(LocallyConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact534 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact541 («conditional_rule.sum-locally-path-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared02.fact542 («conditional_rule.sum-locally-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1357 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

private theorem fact1364 : ¬(TopologyByExample.HasCountableDispersionSet (sp59)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1364 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h2829 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2830 : Nonempty TopologyByExample.IntegerBroom := condition1356
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(DiscreteTopology (sp59)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact190 Shared02.fact533
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(CompactSpace (sp59)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ParacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact222 Shared02.fact545 («conditional_rule.sum-paracompact» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(T0Space (sp57)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(T1Space (sp57)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(T2Space (sp57)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(T25Space (sp57)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : RegularSpace (sp57) :=
  propLogic137 _ _ _ Shared03.fact821 Shared00.fact311 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : CompletelyRegularSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact180 Shared00.fact294 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : NormalSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact220 Shared00.fact308 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : CompletelyNormalSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact179 Shared00.fact292 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1388 : Nonempty (sp74) := by
  have h2876 : Nonempty (sp74) := (by
    let X := WithDiscreteTopology ℝ
    exact (inferInstance))
  exact h2876

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(PreconnectedSpace (sp57)) :=
  have _h2875 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2877 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h2880 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2881 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact1390 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact1389 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

private theorem fact1396 : ¬(TopologyByExample.HasCountableDispersionSet (sp57)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact1396 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h2898 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h2899 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(DiscreteTopology (sp57)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact190 Shared00.fact297
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(CompactSpace (sp57)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ParacompactSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact222 Shared00.fact309 («conditional_rule.sum-paracompact» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(T0Space (sp35)) :=
  propLogic47 _ _ Shared03.fact108 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(T1Space (sp35)) :=
  propLogic1 _ _ fact1410 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ParacompactSpace (sp35) :=
  propLogic81 _ _ _ Shared03.fact108 Shared03.fact90
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(NormalSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact93
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(T2Space (sp35)) :=
  propLogic27 _ _ _ fact1412 fact1413 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(T25Space (sp35)) :=
  propLogic1 _ _ fact1414 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic0 _ _ fact1415 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(RegularSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact117
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic120 _ _ _ Shared03.fact108 Shared03.fact101
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic120 _ _ _ Shared03.fact108 Shared03.fact97
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact116
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : PreconnectedSpace (sp35) :=
  propLogic61 _ _ _ Shared03.fact108 Shared03.fact102
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact115
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic120 _ _ _ Shared03.fact108 Shared03.fact89
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact112
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic84 _ _ _ Shared03.fact108 Shared03.fact114
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic47 _ _ Shared03.fact108
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic24 _ _ Shared03.fact108 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact1427 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic47 _ _ Shared03.fact108
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic47 _ _ Shared03.fact108
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic0 _ _ fact1430 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic1 _ _ fact1414 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic47 _ _ Shared03.fact108 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic0 _ _ fact1410 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(DiscreteTopology (sp35)) :=
  propLogic0 _ _ fact1424 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1417 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1436 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic61 _ _ _ Shared03.fact108 fact1134
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(CompactSpace (sp35)) :=
  propLogic120 _ _ _ Shared03.fact108 Shared03.fact86
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.DispersionCantorChain)))

private theorem fact1440 : TopologyByExample.HasClosedPoint (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(T0Space (sp19)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(T1Space (sp19)) :=
  propLogic1 _ _ fact1441 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ParacompactSpace (sp48) :=
  propLogic14 _ _ Shared03.fact90 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ParacompactSpace (sp19) :=
  propLogic45 _ _ _ fact1440 fact1443 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(NormalSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact93 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(NormalSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1445 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(T2Space (sp19)) :=
  propLogic27 _ _ _ fact1444 fact1446 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(T25Space (sp19)) :=
  propLogic1 _ _ fact1447 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic0 _ _ fact1448 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(RegularSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact117 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(RegularSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1450 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic107 _ _ Shared03.fact101 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic44 _ _ _ fact1440 fact1452 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact97 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic44 _ _ _ fact1440 fact1454 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic13 _ _ Shared03.fact116 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1456 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : PreconnectedSpace (sp48) :=
  propLogic3 _ _ fact1458 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : PreconnectedSpace (sp19) :=
  propLogic43 _ _ _ fact1440 fact1459 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic45 _ _ _ fact1440 fact1458 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic24 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact112 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(LocallyConnectedSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1463 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact114
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1465
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic24 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact1468 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic0 _ _ fact1471 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic1 _ _ fact1447 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic0 _ _ fact1441 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp19)))

private theorem fact1476 : ¬(WeaklyLocallyCompactSpace (sp48)) :=
  propLogic107 _ _ Shared03.fact86 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.DispersionCantorChain)))

private theorem fact1477 : ¬(WeaklyLocallyCompactSpace (sp19)) :=
  propLogic46 _ _ _ fact1440 fact1476
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(DiscreteTopology (sp19)) :=
  propLogic0 _ _ fact1477 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic0 _ _ fact1451 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic0 _ _ fact1479 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic105 _ _ fact1134 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic43 _ _ _ fact1440 fact1481
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(CompactSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact86 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(CompactSpace (sp19)) :=
  propLogic44 _ _ _ fact1440 fact1483 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(T0Space (sp18)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(T1Space (sp18)) :=
  propLogic1 _ _ fact1485 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ParacompactSpace (sp18) :=
  propLogic45 _ _ _ fact1440 fact1443 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(NormalSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1445 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(T2Space (sp18)) :=
  propLogic27 _ _ _ fact1487 fact1488 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(T25Space (sp18)) :=
  propLogic1 _ _ fact1489 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic0 _ _ fact1490 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(RegularSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1450 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic44 _ _ _ fact1440 fact1452 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic44 _ _ _ fact1440 fact1454 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1456 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : PreconnectedSpace (sp18) :=
  propLogic43 _ _ _ fact1440 fact1459 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic45 _ _ _ fact1440 fact1458 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic43 _ _ _ fact1440 fact1498 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1463 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1465
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic24 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact1503 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic0 _ _ fact1506 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic1 _ _ fact1489 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic47 _ _ fact1440 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic0 _ _ fact1485 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp18)))

private theorem fact1511 : ¬(WeaklyLocallyCompactSpace (sp18)) :=
  propLogic46 _ _ _ fact1440 fact1476
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(DiscreteTopology (sp18)) :=
  propLogic0 _ _ fact1511 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic0 _ _ fact1492 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic0 _ _ fact1513 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic43 _ _ _ fact1440 fact1481
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(CompactSpace (sp18)) :=
  propLogic44 _ _ _ fact1440 fact1483 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : T0Space (sp48) :=
  propLogic105 _ _ Shared03.fact118 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : T1Space (sp48) :=
  propLogic105 _ _ Shared03.fact106 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(T2Space (sp48)) :=
  propLogic32 _ _ Shared03.fact94 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(T25Space (sp48)) :=
  propLogic107 _ _ Shared03.fact121 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic107 _ _ Shared03.fact105 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic0 _ _ fact1465 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp48)))

private theorem condition1523 : Nonempty TopologyByExample.DispersionCantorChain := by
  have h3150 : Nonempty TopologyByExample.DispersionCantorChain := inferInstance
  exact h3150

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  have _h3151 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h3156 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.DispersionCantorChain)))

private theorem fact1527 : ¬(Subsingleton (sp48)) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic48 _ _ _ fact1458 fact1527 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact95 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact1529 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic9 _ _ _ fact1459 fact1530 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact1519 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h3171 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h3174 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic32 _ _ Shared03.fact96 («conditional_rule.uniform-cone-completely-metrizable-reflection»
    (X := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(T0Space (sp28)) :=
  propLogic107 _ _ fact1346 («conditional_rule.uniform-cone-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(T1Space (sp28)) :=
  propLogic107 _ _ fact1347 («conditional_rule.uniform-cone-t1» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(T2Space (sp28)) :=
  propLogic32 _ _ fact1348 («conditional_rule.uniform-cone-t2-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(T25Space (sp28)) :=
  propLogic107 _ _ fact1349 («conditional_rule.uniform-cone-urysohn» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic107 _ _ fact1350 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(RegularSpace (sp28)) :=
  propLogic32 _ _ fact1351 («conditional_rule.uniform-cone-regular-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic107 _ _ fact1352 («conditional_rule.uniform-cone-completely-regular» (X := (sp59)))

private theorem fact1543 : TopologyByExample.CountablyParacompactSpace (sp59) :=
  propLogic137 _ _ _ fact1031 Shared02.fact532 («conditional_rule.sum-countably-paracompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : NormalSpace (sp28) :=
  propLogic80 _ _ _ fact1353 fact1543 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic32 _ _ fact1354 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic13 _ _ fact1355 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : PreconnectedSpace (sp28) :=
  propLogic3 _ _ fact1547 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : TopologyByExample.ArcConnectedSpace (sp28) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(LocallyConnectedSpace (sp28)) :=
  propLogic32 _ _ fact1360 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic32 _ _ fact1361 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic0 _ _ fact1551 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp28)))

private theorem condition1553 : Nonempty (sp59) := by
  have h3214 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  let : Nonempty (ℝ × WithTopology Bool ⊤) := h3214
  have h3213 : Nonempty (sp59) := inferInstance
  exact h3213

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  have _h3215 : Nonempty (sp59) := condition1553
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact1554 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  have _h3220 : Nonempty (sp59) := condition1553
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic1 _ _ fact1537 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic1 _ _ fact1537 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic1 _ _ fact1538 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(ZeroDimensionalSpace (sp28)) :=
  have _h3229 : Nonempty (sp59) := condition1553
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  have _h3232 : Nonempty (sp59) := condition1553
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic32 _ _ fact1373 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(DiscreteTopology (sp28)) :=
  propLogic0 _ _ fact1562 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic32 _ _ fact1374 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic105 _ _ fact1375 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(CompactSpace (sp28)) :=
  propLogic32 _ _ fact1376 («conditional_rule.uniform-cone-compact-reflection» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ParacompactSpace (sp28) :=
  propLogic14 _ _ fact1377 («conditional_rule.uniform-cone-paracompact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(T0Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact129 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(T1Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact131 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(T2Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact133 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(T25Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact135 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact127 Shared03.fact29 fact137
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : RegularSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact127 Shared03.fact29 fact147 Shared03.fact0
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : CompletelyRegularSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact127 Shared03.fact29 fact153 Shared03.fact19
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : NormalSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact127 Shared03.fact29 fact161 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : CompletelyNormalSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact127 Shared03.fact29 fact173 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

private theorem fact1577 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) :=
  propLogic73 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact351
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact1577
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact127 Shared03.fact29 fact178 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact127 Shared03.fact29 fact180 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact127 Shared03.fact29 fact183 Shared03.fact3
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(LocallyConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact192
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact194
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact127 Shared03.fact29 fact196
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic8 _ _ _ fact1580 fact1585 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp1)))

private theorem fact1587 : ¬(TopologyByExample.UltraconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact36
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic141 _ _ _ _ fact1580 fact1583 fact1587 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp1)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(DiscreteTopology (sp1)) :=
  propLogic192 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact5 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic192 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DoubleArrow :=
  propLogic3 _ _ fact158 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact1597 Shared02.fact1031 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact1599 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic105 _ _ fact1598 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact1600 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic70 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact339 fact1599
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact127 Shared03.fact29 fact1600 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(CompactSpace (sp1)) :=
  propLogic192 _ _ _ _ _ fact127 Shared03.fact29 Shared03.fact7 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ParacompactSpace TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact142 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ParacompactSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact1603 Shared02.fact1048 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact1605 : ParacompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic14 _ _ fact1604 («conditional_rule.uniform-cone-paracompact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact1606 : ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic72 _ _ _ _ _ Shared01.fact347 fact128 Shared01.fact356 fact1605
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) (Y := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ParacompactSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact127 Shared03.fact29 fact1606 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(T0Space (sp50)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(T1Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(T2Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(T25Space (sp50)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : RegularSpace (sp50) :=
  propLogic137 _ _ _ Shared03.fact821 Shared02.fact506 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : CompletelyRegularSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact180 Shared02.fact488 («conditional_rule.sum-completely-regular»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : NormalSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact220 Shared03.fact468 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : CompletelyNormalSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact179 Shared03.fact429 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition1618 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h3348 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h3348

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(PreconnectedSpace (sp50)) :=
  have _h3347 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3349 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1618
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h3352 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3353 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1618
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact1620 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : LocallyConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact209 Shared03.fact417 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic0 _ _ fact1619 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp50)))

private theorem fact1626 : ¬(TopologyByExample.HasCountableDispersionSet (sp50)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact1626 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h3370 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3371 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1618
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(DiscreteTopology (sp50)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact190 Shared03.fact445
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(CompactSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ParacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact222 Shared02.fact504 («conditional_rule.sum-paracompact» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(T0Space (sp64)) :=
  propLogic179 _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(T1Space (sp64)) :=
  propLogic179 _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(T2Space (sp64)) :=
  propLogic179 _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(T25Space (sp64)) :=
  propLogic179 _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : RegularSpace (sp64) :=
  propLogic178 _ _ Shared03.fact821 Shared03.fact821 («conditional_rule.sum-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : CompletelyRegularSpace (sp64) :=
  propLogic178 _ _ Shared01.fact180 Shared01.fact180 («conditional_rule.sum-completely-regular» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : NormalSpace (sp64) :=
  propLogic178 _ _ Shared01.fact220 Shared01.fact220 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : CompletelyNormalSpace (sp64) :=
  propLogic178 _ _ Shared01.fact179 Shared01.fact179 («conditional_rule.sum-completely-normal» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : PerfectlyNormalSpace (sp64) :=
  propLogic178 _ _ Shared01.fact224 Shared01.fact224 («conditional_rule.sum-perfectly-normal» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(PreconnectedSpace (sp64)) :=
  have _h3416 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3417 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h3420 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3421 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1651 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : LocallyConnectedSpace (sp64) :=
  propLogic178 _ _ Shared01.fact209 Shared01.fact209 («conditional_rule.sum-locally-connected» (X
    := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : LocallyPathConnectedSpace (sp64) :=
  propLogic178 _ _ Shared01.fact210 Shared01.fact210 («conditional_rule.sum-locally-path-connected»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : TopologyByExample.LocallyArcConnectedSpace (sp64) :=
  propLogic178 _ _ Shared01.fact205 Shared01.fact205 («conditional_rule.sum-locally-arc-connected»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact1650 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

private theorem fact1657 : ¬(TopologyByExample.HasCountableDispersionSet (sp64)) :=
  propLogic179 _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1657 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h3438 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  have _h3439 : Nonempty (ℝ × WithTopology Bool ⊤) := condition1015
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(DiscreteTopology (sp64)) :=
  propLogic179 _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic178 _ _ Shared01.fact190 Shared01.fact190 («conditional_rule.sum-countably-metacompact»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(CompactSpace (sp64)) :=
  propLogic179 _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ParacompactSpace (sp64) :=
  propLogic178 _ _ Shared01.fact222 Shared01.fact222 («conditional_rule.sum-paracompact» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(T0Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact807
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(T1Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact808
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(T2Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact809
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(T25Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(RegularSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : NormalSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact216 Shared00.fact797
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : CompletelyNormalSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact178 Shared00.fact775
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : PreconnectedSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact182 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact181 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : TopologyByExample.ArcConnectedSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact78 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : LocallyConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact207 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : LocallyPathConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact206 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : TopologyByExample.LocallyArcConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact954 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic8 _ _ _ fact1682 fact1687 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic8 _ _ _ fact1684 fact1687 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(DiscreteTopology (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact188 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(CompactSpace (sp26)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ParacompactSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared00.fact782 Shared01.fact221 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologyByExample.BiconnectedSpace (ℝ × WithTopology Bool ⊤)) :=
  propLogic194 _ _ _ Shared01.fact46 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℝ)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologyByExample.HasDispersionPoint (ℝ × WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact1701 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X := (ℝ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(T0Space (sp55)) :=
  have _h3528 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3529 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(T1Space (sp55)) :=
  have _h3532 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3533 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(T2Space (sp55)) :=
  have _h3536 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3537 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact94 («conditional_rule.product-t2» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(T25Space (sp55)) :=
  have _h3540 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3541 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact121 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  have _h3544 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3545 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact105 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(RegularSpace (sp55)) :=
  have _h3548 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3549 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact117 («conditional_rule.product-regular» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(CompletelyRegularSpace (sp55)) :=
  have _h3552 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3553 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact101 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(NormalSpace (sp55)) :=
  have _h3556 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared03.fact93 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(CompletelyNormalSpace (sp55)) :=
  have _h3559 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared03.fact97 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(PerfectlyNormalSpace (sp55)) :=
  have _h3562 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared03.fact116 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : PreconnectedSpace (sp55) :=
  propLogic5 _ _ _ Shared03.fact102 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h3567 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3568 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact115 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1714 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(LocallyConnectedSpace (sp55)) :=
  have _h3573 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3574 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact112 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(LocallyPathConnectedSpace (sp55)) :=
  have _h3577 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3578 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact114 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1717 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic167 _ _ _ Shared03.fact88 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1719 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : TopologyByExample.StronglyConnectedSpace (sp55) :=
  propLogic5 _ _ _ Shared03.fact91 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  have _h3589 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3590 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TotallyDisconnectedSpace (sp55)) :=
  have _h3593 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3594 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact119 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TotallySeparatedSpace (sp55)) :=
  have _h3597 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3598 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact120 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(ZeroDimensionalSpace (sp55)) :=
  have _h3601 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3602 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact122 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  have _h3605 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3606 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact103 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(DiscreteTopology (sp55)) :=
  have _h3609 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic28 _ _ Shared03.fact104 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  have _h3612 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3613 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact95 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  have _h3616 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3617 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact96 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic172 _ _ _ _ _ fact1134 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(CompactSpace (sp55)) :=
  have _h3622 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3623 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic100 _ _ _ Shared03.fact86 («conditional_rule.product-compact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ParacompactSpace (sp55) :=
  propLogic126 _ _ _ Shared03.fact90 Shared03.fact689
    («conditional_rule.product-paracompact-compact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : T0Space (sp27) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact103 Shared03.fact118
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : T1Space (sp27) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact95 Shared03.fact106
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(T2Space (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact90
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(T25Space (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(RegularSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(NormalSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : PreconnectedSpace (sp27) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact107 Shared03.fact102
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h3660 : Nontrivial TopologyByExample.DispersionCantorChain := condition423
  propLogic69 _ _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact107 Shared03.fact102
    Shared01.fact115 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact1749 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : TopologyByExample.StronglyConnectedSpace (sp27) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact94 Shared03.fact91
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(DiscreteTopology (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact110 fact1134
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(CompactSpace (sp27)) :=
  propLogic122 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ParacompactSpace (sp27) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact108 Shared01.fact119 Shared03.fact90
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : T0Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1003 Shared03.fact118
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(T1Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(T2Space (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(T25Space (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(RegularSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(NormalSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : PreconnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1020 Shared03.fact102
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : TopologyByExample.HasDispersionPoint (sp32) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1038 Shared03.fact106
    Shared01.fact1022 Shared03.fact84 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop))
    (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : TopologyByExample.BiconnectedSpace (sp32) :=
  propLogic3 _ _ fact1779 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : TopologyByExample.StronglyConnectedSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1034 Shared03.fact91
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(DiscreteTopology (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1025 fact1134
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(CompactSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ParacompactSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact108 Shared01.fact1032 Shared03.fact90
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : T0Space (sp30) :=
  propLogic178 _ _ Shared03.fact118 Shared03.fact118 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : T1Space (sp30) :=
  propLogic178 _ _ Shared03.fact106 Shared03.fact106 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(T2Space (sp30)) :=
  propLogic179 _ _ Shared03.fact94 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(T25Space (sp30)) :=
  propLogic179 _ _ Shared03.fact121 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact105 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(RegularSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact117 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact101 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(NormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact93 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact97 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact116 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(PreconnectedSpace (sp30)) :=
  have _h3769 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3770 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  have _h3773 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3774 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic0 _ _ fact1804 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact112 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact114 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact111 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact1803 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact1809 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  have _h3789 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  have _h3790 : Nonempty TopologyByExample.DispersionCantorChain := condition1523
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : TopologyByExample.TotallyPathDisconnectedSpace (sp30) :=
  propLogic178 _ _ Shared03.fact113 Shared03.fact113
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact119 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact120 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact122 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact103 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(DiscreteTopology (sp30)) :=
  propLogic179 _ _ Shared03.fact104 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact95 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact96 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic178 _ _ fact1134 fact1134 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(CompactSpace (sp30)) :=
  propLogic179 _ _ Shared03.fact86 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ParacompactSpace (sp30) :=
  propLogic178 _ _ Shared03.fact90 Shared03.fact90 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : TopologyByExample.BiconnectedSpace TopologyByExample.DoubledBridgePoint
    := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(CompactSpace TopologyByExample.DoubledBridgePoint) :=
    TopologyByExample.DoubledBridgePoint.not_compactSpace

private theorem fact1825 : ¬(Finite TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1824 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : T0Space TopologyByExample.DoubledBridgePoint :=
  propLogic189 _ _ _ fact1823 fact1825 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X :=
    (TopologyByExample.DoubledBridgePoint)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.DoubledBridgePoint) :=
    TopologyByExample.DoubledBridgePoint.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : T1Space TopologyByExample.DoubledBridgePoint :=
  propLogic202 _ _ _ _ fact1823 fact1827 fact1825 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X :=
    (TopologyByExample.DoubledBridgePoint)) (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(T2Space TopologyByExample.DoubledBridgePoint) :=
    TopologyByExample.DoubledBridgePoint.not_t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(T25Space TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1829 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1830 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(RegularSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic12 _ _ _ fact1826 fact1830 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(CompletelyRegularSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic38 _ _ _ fact1826 fact1831 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.DoubledBridgePoint)))

private theorem fact1834 : R0Space TopologyByExample.DoubledBridgePoint :=
  propLogic3 _ _ fact1828 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(NormalSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic39 _ _ _ fact1834 fact1833 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(CompletelyNormalSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1835 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(PerfectlyNormalSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1836 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : PreconnectedSpace TopologyByExample.DoubledBridgePoint :=
  propLogic4 _ _ fact1823 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DoubledBridgePoint) :=
    TopologyByExample.DoubledBridgePoint.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic11 _ _ _ fact1823 fact1839 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1840 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(LocallyConnectedSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic11 _ _ _ fact1823 fact1839 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(LocallyPathConnectedSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1842 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1843 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DoubledBridgePoint :=
  propLogic36 _ _ _ fact1828 fact1823 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

private theorem condition1846 : Nonempty TopologyByExample.DoubledBridgePoint := by
  have h3852 : Nonempty TopologyByExample.DoubledBridgePoint := inferInstance
  exact h3852

private theorem fact1847 : ¬(Subsingleton TopologyByExample.DoubledBridgePoint) :=
  have _h3853 : Nonempty TopologyByExample.DoubledBridgePoint := condition1846
  propLogic1 _ _ fact1827 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TotallyDisconnectedSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic9 _ _ _ fact1838 fact1847 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TotallySeparatedSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1829 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.DoubledBridgePoint)))

private theorem fact1850 : ¬(IndiscreteTopology TopologyByExample.DoubledBridgePoint) :=
  propLogic1 _ _ fact1824 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(ZeroDimensionalSpace TopologyByExample.DoubledBridgePoint) :=
  propLogic9 _ _ _ fact1838 fact1850 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic11 _ _ _ fact1823 fact1839 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1829 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(DiscreteTopology TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1853 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DoubledBridgePoint) :=
  propLogic0 _ _ fact1853 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ParacompactSpace TopologyByExample.DoubledBridgePoint := inferInstance

private theorem fact1857 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.DoubledBridgePoint :=
  propLogic3 _ _ fact1856 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DoubledBridgePoint :=
  propLogic3 _ _ fact1857 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.DoubledBridgePoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : T0Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact570 Shared03.fact118
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : T1Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact551 Shared03.fact106
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(T2Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact94
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(T25Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact121
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact105
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(RegularSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact117
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact101
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(NormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact93
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact97
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact116
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : PreconnectedSpace (sp14) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact554 Shared03.fact102
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact115
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact89
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(LocallyConnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact112
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact114
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact111
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : TopologyByExample.HasDispersionPoint (sp14) :=
  propLogic211 _ _ _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact551 Shared03.fact106
    Shared00.fact535 Shared03.fact84 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : TopologyByExample.BiconnectedSpace (sp14) :=
  propLogic3 _ _ fact1875 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : TopologyByExample.TotallyPathDisconnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact550 Shared03.fact113
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact119
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact120
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact122
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact103
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(DiscreteTopology (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact104
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact95
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact96
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact556 fact1134
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(CompactSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared03.fact86
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ParacompactSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 Shared03.fact108 Shared00.fact547 Shared03.fact90
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.DispersionCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : T0Space (sp41) :=
  propLogic49 _ _ _ Shared03.fact144 Shared00.fact302 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : T1Space (sp41) :=
  propLogic49 _ _ _ Shared03.fact133 Shared00.fact301 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : T2Space (sp41) :=
  propLogic49 _ _ _ Shared03.fact130 Shared00.fact300 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : T25Space (sp41) :=
  propLogic49 _ _ _ Shared03.fact147 Shared00.fact316 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : TopologyByExample.FunctionallyHausdorffSpace (sp41) :=
  propLogic49 _ _ _ Shared03.fact140 Shared00.fact303 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : RegularSpace (sp41) :=
  propLogic49 _ _ _ Shared03.fact141 Shared00.fact311 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.ErdosNormExtension)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : CompletelyRegularSpace (sp41) :=
  propLogic49 _ _ _ Shared03.fact135 Shared00.fact294 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ParacompactSpace (sp41) :=
  propLogic126 _ _ _ Shared03.fact129 Shared00.fact289
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.ErdosNormExtension))
    (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : NormalSpace (sp41) :=
  propLogic5 _ _ _ fact1896 fact1891 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp41)))

private theorem fact1898 : FirstCountableTopology TopologyByExample.ErdosNormExtension :=
  propLogic3 _ _ Shared03.fact142 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared00.fact310 Shared03.fact133 fact1898 fact651
    («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(PerfectlyNormalSpace (sp41)) :=
  have _h3957 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  propLogic28 _ _ Shared00.fact310 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(PreconnectedSpace TopologyByExample.ErdosNormExtension) :=
  propLogic38 _ _ _ Shared03.fact132 fact651 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(PreconnectedSpace (sp41)) :=
  have _h3962 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h3963 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact1901 («conditional_rule.product-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ErdosNormExtension) :=
  propLogic1 _ _ fact1901 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h3968 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h3969 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact1903 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact1904 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(LocallyConnectedSpace (sp41)) :=
  have _h3974 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h3975 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact652 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(LocallyPathConnectedSpace (sp41)) :=
  have _h3978 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h3979 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact654 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact1907 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp41)))

private theorem fact1909 : ¬(Subsingleton TopologyByExample.ErdosNormExtension) :=
  propLogic1 _ _ fact651 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic194 _ _ _ fact1909 Shared00.fact312
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1910 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ErdosNormExtension) :=
  propLogic1 _ _ fact1901 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h3992 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h3993 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact1912 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : TopologyByExample.TotallyPathDisconnectedSpace (sp41) :=
  propLogic49 _ _ _ Shared03.fact145 Shared00.fact314 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : TotallyDisconnectedSpace (sp41) :=
  propLogic49 _ _ _ Shared03.fact132 Shared00.fact313 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TotallySeparatedSpace (sp41)) :=
  have _h4000 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4001 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ Shared03.fact146 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(ZeroDimensionalSpace (sp41)) :=
  have _h4004 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4005 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ Shared03.fact148 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  have _h4008 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4009 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ Shared03.fact143 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(DiscreteTopology (sp41)) :=
  have _h4012 : Nonempty (sp74) := condition1388
  propLogic28 _ _ fact651 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  have _h4015 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4016 : Nonempty (sp74) := condition1388
  propLogic93 _ _ _ Shared00.fact290 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  have _h4019 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4020 : Nonempty (sp74) := condition1388
  propLogic93 _ _ _ Shared00.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic215 _ _ _ _ _ Shared03.fact138 Shared00.fact289
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(CompactSpace (sp41)) :=
  have _h4025 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  have _h4026 : Nonempty (sp74) := condition1388
  propLogic68 _ _ _ fact671 («conditional_rule.product-compact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : T0Space (sp40) :=
  propLogic138 _ _ _ Shared00.fact302 Shared03.fact144 («conditional_rule.sum-t0» (X := (sp74)) (Y
    := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : T1Space (sp40) :=
  propLogic138 _ _ _ Shared00.fact301 Shared03.fact133 («conditional_rule.sum-t1» (X := (sp74)) (Y
    := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : T2Space (sp40) :=
  propLogic138 _ _ _ Shared00.fact300 Shared03.fact130 («conditional_rule.sum-t2» (X := (sp74)) (Y
    := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : T25Space (sp40) :=
  propLogic138 _ _ _ Shared00.fact316 Shared03.fact147 («conditional_rule.sum-urysohn» (X :=
    (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : TopologyByExample.FunctionallyHausdorffSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact303 Shared03.fact140
    («conditional_rule.sum-functionally-hausdorff» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : RegularSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact311 Shared03.fact141 («conditional_rule.sum-regular» (X :=
    (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : CompletelyRegularSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact294 Shared03.fact135 («conditional_rule.sum-completely-regular»
    (X := (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : NormalSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact308 Shared03.fact131 («conditional_rule.sum-normal» (X := (sp74))
    (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : CompletelyNormalSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact292 Shared03.fact128 («conditional_rule.sum-completely-normal» (X
    := (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(PreconnectedSpace (sp40)) :=
  have _h4049 : Nonempty (sp74) := condition1388
  have _h4050 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  have _h4053 : Nonempty (sp74) := condition1388
  have _h4054 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact1935 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic97 _ _ _ fact652 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic97 _ _ _ fact654 («conditional_rule.sum-locally-path-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic97 _ _ _ fact656 («conditional_rule.sum-locally-arc-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1934 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1940 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  have _h4069 : Nonempty (sp74) := condition1388
  have _h4070 : Nonempty TopologyByExample.ErdosNormExtension := condition644
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : TopologyByExample.TotallyPathDisconnectedSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact314 Shared03.fact145
    («conditional_rule.sum-totally-path-disconnected» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : TotallyDisconnectedSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact313 Shared03.fact132 («conditional_rule.sum-totally-disconnected»
    (X := (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic97 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic97 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic97 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(DiscreteTopology (sp40)) :=
  propLogic97 _ _ _ fact651 («conditional_rule.sum-discrete» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact297 Shared03.fact138
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(CompactSpace (sp40)) :=
  propLogic97 _ _ _ fact671 («conditional_rule.sum-compact» (X := (sp74)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ParacompactSpace (sp40) :=
  propLogic138 _ _ _ Shared00.fact309 Shared03.fact129 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : T0Space (sp51) :=
  propLogic138 _ _ _ Shared02.fact37 Shared03.fact144 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : T1Space (sp51) :=
  propLogic138 _ _ _ Shared02.fact2 Shared03.fact133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : T2Space (sp51) :=
  propLogic138 _ _ _ Shared02.fact1 Shared03.fact130 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : T25Space (sp51) :=
  propLogic138 _ _ _ Shared02.fact39 Shared03.fact147 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact28 Shared03.fact140
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : RegularSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact35 Shared03.fact141 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : CompletelyRegularSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact21 Shared03.fact135 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : NormalSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact16 Shared03.fact131 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : CompletelyNormalSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact15 Shared03.fact128 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : PerfectlyNormalSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact25 Shared03.fact127 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : TotallyDisconnectedSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact19 Shared03.fact132 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(DiscreteTopology (sp51)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(PreconnectedSpace (sp51)) :=
  propLogic38 _ _ _ fact1964 fact1965 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  propLogic1 _ _ fact1966 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact1967 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact1966 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1972 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : TopologyByExample.TotallyPathDisconnectedSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact38 Shared03.fact145
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic97 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic97 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic97 _ _ _ Shared03.fact143 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact24 Shared03.fact138 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(CompactSpace (sp51)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ParacompactSpace (sp51) :=
  propLogic138 _ _ _ Shared02.fact34 Shared03.fact129 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : T0Space (sp71) :=
  propLogic5 _ _ _ Shared00.fact302 Shared03.fact784 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : T1Space (sp71) :=
  propLogic5 _ _ _ Shared00.fact301 Shared03.fact760 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : T2Space (sp71) :=
  propLogic5 _ _ _ Shared00.fact300 Shared03.fact759 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : T25Space (sp71) :=
  propLogic5 _ _ _ Shared00.fact316 Shared03.fact1060 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : TopologyByExample.FunctionallyHausdorffSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact303 Shared03.fact1057 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : RegularSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact311 Shared03.fact780 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : CompletelyRegularSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact294 Shared03.fact782 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ParacompactSpace (sp71) :=
  propLogic101 _ _ _ Shared00.fact289 Shared03.fact778
    («conditional_rule.product-compact-paracompact» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : NormalSpace (sp71) :=
  propLogic5 _ _ _ fact1991 fact1986 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic98 _ _ _ _ _ _ _ _ _ Shared00.fact310 Shared03.fact760 Shared03.fact1055
    Shared03.fact789 («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (sp74)) (Y := (ℚ)))

private theorem condition1994 : Nonempty ℚ := by
  have h4175 : Nonempty ℚ := inferInstance
  exact h4175

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(PerfectlyNormalSpace (sp71)) :=
  have _h4176 : Nonempty ℚ := condition1994
  propLogic28 _ _ Shared00.fact310 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(PreconnectedSpace (sp74)) :=
  propLogic38 _ _ _ Shared00.fact313 Shared00.fact298 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(PreconnectedSpace (sp71)) :=
  have _h4181 : Nonempty (sp74) := condition1388
  have _h4182 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ fact1996 («conditional_rule.product-connected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic8 _ _ _ Shared00.fact304 Shared00.fact312 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  propLogic7 _ _ _ Shared00.fact300 fact1998 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h4189 : Nonempty (sp74) := condition1388
  have _h4190 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ fact1999 («conditional_rule.product-path-connected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact2000 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(LocallyConnectedSpace (sp71)) :=
  have _h4195 : Nonempty (sp74) := condition1388
  have _h4196 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.product-locally-connected» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(LocallyPathConnectedSpace (sp71)) :=
  have _h4199 : Nonempty (sp74) := condition1388
  have _h4200 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.product-locally-path-connected» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact2003 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic167 _ _ _ Shared00.fact312 Shared03.fact1058
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact2005 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

private theorem fact2007 : SeqCompactSpace (sp74) :=
  (by
    let X := WithDiscreteTopology ℝ
    exact (TopologyByExample.FortSpaces.seqCompactSpace))

private theorem fact2008 : TopologyByExample.HasNontrivialConvergentSequence (sp74) :=
  propLogic226 _ _ _ fact2007 Shared00.fact299 (fun _ h2 ↦
    «conditional_rule.sequentially-compact-infinite-implies-has-nontrivial-convergent-sequence» (X
    := (sp74)) (h2 := h2))

private theorem fact2009 : ¬(TopologyByExample.FSpace (sp74)) :=
  propLogic227 _ _ _ _ Shared00.fact294 Shared00.fact300 fact2008 (fun _ _ _ ↦
    «conditional_rule.f-space-completely-regular-t2-implies-not-has-nontrivial-convergent-sequence»
    (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  propLogic1 _ _ fact2009 (fun _ ↦ «conditional_rule.strongly-connected-implies-f-space» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h4216 : Nonempty (sp74) := condition1388
  have _h4217 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ fact2010 («conditional_rule.product-strongly-connected» (X := (sp74)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : TopologyByExample.TotallyPathDisconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact314 Shared03.fact1059 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : TotallyDisconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact313 Shared03.fact786 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : TotallySeparatedSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact315 Shared03.fact785 (fun _ _ ↦
    «conditional_rule.product-totally-separated.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ZeroDimensionalSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact293 Shared03.fact783 (fun _ _ ↦
    «conditional_rule.product-zero-dimensional.forward» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  have _h4228 : Nonempty (sp74) := condition1388
  have _h4229 : Nonempty ℚ := condition1994
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.product-scattered» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(DiscreteTopology (sp71)) :=
  have _h4232 : Nonempty ℚ := condition1994
  propLogic28 _ _ Shared00.fact298 («conditional_rule.product-discrete-first-factor» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  have _h4235 : Nonempty (sp74) := condition1388
  have _h4236 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.product-metrizable» (X := (sp74)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  have _h4239 : Nonempty (sp74) := condition1388
  have _h4240 : Nonempty ℚ := condition1994
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic99 _ _ _ _ _ Shared00.fact289 Shared03.fact1054
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(CompactSpace (sp71)) :=
  have _h4245 : Nonempty (sp74) := condition1388
  have _h4246 : Nonempty ℚ := condition1994
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.product-compact» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : T0Space (sp72) :=
  propLogic138 _ _ _ Shared00.fact302 Shared03.fact784 («conditional_rule.sum-t0» (X := (sp74)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : T1Space (sp72) :=
  propLogic138 _ _ _ Shared00.fact301 Shared03.fact760 («conditional_rule.sum-t1» (X := (sp74)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : T2Space (sp72) :=
  propLogic138 _ _ _ Shared00.fact300 Shared03.fact759 («conditional_rule.sum-t2» (X := (sp74)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : T25Space (sp72) :=
  propLogic138 _ _ _ Shared00.fact316 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : TopologyByExample.FunctionallyHausdorffSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact303 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : RegularSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact311 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : CompletelyRegularSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact294 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : NormalSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact308 Shared03.fact779 («conditional_rule.sum-normal» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : CompletelyNormalSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact292 Shared03.fact1052 («conditional_rule.sum-completely-normal»
    (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(PreconnectedSpace (sp72)) :=
  have _h4269 : Nonempty (sp74) := condition1388
  have _h4270 : Nonempty ℚ := condition1994
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h4273 : Nonempty (sp74) := condition1388
  have _h4274 : Nonempty ℚ := condition1994
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2033 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(LocallyConnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(LocallyPathConnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact2032 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact2038 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h4289 : Nonempty (sp74) := condition1388
  have _h4290 : Nonempty ℚ := condition1994
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : TopologyByExample.TotallyPathDisconnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact314 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : TotallyDisconnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact313 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : TotallySeparatedSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact315 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ZeroDimensionalSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact293 Shared03.fact783 («conditional_rule.sum-zero-dimensional» (X
    := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ¬(DiscreteTopology (sp72)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact297 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(CompactSpace (sp72)) :=
  propLogic97 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ParacompactSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact309 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : CompactSpace TopologyByExample.DispersionTailOnePointNat :=
    TopologyByExample.DispersionTailOnePointNat.compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : TopologyByExample.ScatteredSpace
    TopologyByExample.DispersionTailOnePointNat :=
    TopologyByExample.DispersionTailOnePointNat.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : T0Space TopologyByExample.DispersionTailOnePointNat :=
  propLogic4 _ _ fact2053 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2055 : Nonempty TopologyByExample.DispersionTailOnePointNat := by
  have h4318 : Nonempty TopologyByExample.DispersionTailOnePointNat := inferInstance
  exact h4318

private theorem fact2056 : TopologyByExample.HasClosedPoint
    TopologyByExample.DispersionTailOnePointNat :=
  have _h4319 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic6 _ _ _ fact2052 fact2054 (fun _ _ ↦
    «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : T0Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact533 fact2054
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailOnePointNat :=
    TopologyByExample.DispersionTailOnePointNat.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : PreconnectedSpace TopologyByExample.DispersionTailOnePointNat :=
  propLogic3 _ _ fact2058 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionTailOnePointNat :=
    TopologyByExample.DispersionTailOnePointNat.hasDispersionPoint

private theorem fact2061 : TopologyByExample.HasIsolatedPoint
    TopologyByExample.DispersionTailOnePointNat :=
  propLogic221 _ _ _ fact2053 fact2060 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-implies-not-dispersion-point» (X :=
    (TopologyByExample.DispersionTailOnePointNat)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
    TopologyByExample.DispersionTailOnePointNat.not_pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2062 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2064 : ¬(Subsingleton TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2063 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(T1Space TopologyByExample.DispersionTailOnePointNat) :=
  propLogic106 _ _ _ _ fact2059 fact2061 fact2064 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(T1Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2065 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2067 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2062 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(NormalSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic8 _ _ _ fact2058 fact2067 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(T2Space TopologyByExample.DispersionTailOnePointNat) :=
  propLogic9 _ _ _ fact2052 fact2068 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(T2Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2069 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(T25Space TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2069 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(T25Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2071 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic12 _ _ _ fact2058 fact2064 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2073
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2075 : WeaklyLocallyCompactSpace TopologyByExample.DispersionTailOnePointNat :=
  propLogic4 _ _ fact2052 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2076 : ¬(IndiscreteTopology TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2062 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(CompletelyRegularSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic2 _ _ _ fact2058 fact2076 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(RegularSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic39 _ _ _ fact2075 fact2077 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(RegularSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2078 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2077
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(NormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2068 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(CompletelyNormalSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2068 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2082
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(PerfectlyNormalSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2082 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2084
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : PreconnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact524 fact2059
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2062
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2063 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(LocallyConnectedSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic11 _ _ _ fact2060 fact2062 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2089
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2089 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2091
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2091 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2093
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem condition2095 : Nontrivial TopologyByExample.DispersionTailOnePointNat := by
  have h4391 : Nontrivial TopologyByExample.DispersionTailOnePointNat := inferInstance
  exact h4391

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h4392 : Nontrivial TopologyByExample.DispersionTailOnePointNat := condition2095
  propLogic110 _ _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact524 fact2059 Shared03.fact540
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact2096 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : TopologyByExample.StronglyConnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact526 fact2058
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2065 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2099
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(DiscreteTopology TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2089 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TotallyDisconnectedSpace TopologyByExample.DispersionTailOnePointNat)
    :=
  propLogic9 _ _ _ fact2059 fact2101 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2102
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TotallySeparatedSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic1 _ _ fact2069 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2104
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(ZeroDimensionalSpace TopologyByExample.DispersionTailOnePointNat) :=
  propLogic9 _ _ _ fact2059 fact2076 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2106
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : TopologyByExample.ScatteredSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact516 fact2053
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(DiscreteTopology (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2101 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic12 _ _ _ fact2053 fact2106 (fun _ _ ↦
    «conditional_rule.scattered-metrizable-implies-zero-dimensional» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 fact2056 fact2110 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionTailOnePointNat) :=
  propLogic0 _ _ fact2110 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 fact2056 fact2112
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2114 : CountablyCompactSpace TopologyByExample.DispersionTailOnePointNat :=
  propLogic4 _ _ fact2052 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

private theorem fact2115 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.DispersionTailOnePointNat :=
  propLogic4 _ _ fact2114 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionTailOnePointNat :=
  propLogic3 _ _ fact2115 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact537 fact2116
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(CompactSpace (sp17)) :=
  propLogic111 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ParacompactSpace TopologyByExample.DispersionTailOnePointNat :=
  propLogic4 _ _ fact2052 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ParacompactSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 fact2056 Shared03.fact523 fact2119
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : T0Space (sp56) :=
  propLogic137 _ _ _ Shared02.fact37 Shared00.fact302 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : T1Space (sp56) :=
  propLogic137 _ _ _ Shared02.fact2 Shared00.fact301 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : T2Space (sp56) :=
  propLogic137 _ _ _ Shared02.fact1 Shared00.fact300 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : T25Space (sp56) :=
  propLogic137 _ _ _ Shared02.fact39 Shared00.fact316 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : TopologyByExample.FunctionallyHausdorffSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact28 Shared00.fact303
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : RegularSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact35 Shared00.fact311 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : CompletelyRegularSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact21 Shared00.fact294 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : NormalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact16 Shared00.fact308 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : CompletelyNormalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact15 Shared00.fact292 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic93 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : TotallyDisconnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact19 Shared00.fact313 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(DiscreteTopology (sp56)) :=
  propLogic68 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(PreconnectedSpace (sp56)) :=
  propLogic38 _ _ _ fact2131 fact2132 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : TopologyByExample.ScatteredSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact30 Shared00.fact304 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  propLogic176 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  propLogic8 _ _ _ fact2134 fact2135 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2136 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(LocallyConnectedSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic8 _ _ _ fact2134 fact2135 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ParacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact34 Shared00.fact309 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(CompactSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic174 _ _ _ _ fact2142 fact2134 fact2143 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : TopologyByExample.TotallyPathDisconnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact38 Shared00.fact314
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Appert)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : TotallySeparatedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact0 Shared00.fact315 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ZeroDimensionalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact20 Shared00.fact293 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact24 Shared00.fact297 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.Appert)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : TopologicalSpace.MetrizableSpace
    TopologyByExample.FiniteSupportSequences :=
    TopologyByExample.FiniteSupportSequences.metrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : T2Space TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2151 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : T1Space TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2152 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : T0Space TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2153 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : T0Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1119 fact2154 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : T1Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1105 fact2153 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : T2Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1104 fact2152 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := (TopologyByExample.FiniteSupportSequences)))

private theorem fact2158 : TopologyByExample.SubmetrizableSpace
    TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2151 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2158 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : T25Space TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2159 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : T25Space (sp62) :=
  propLogic137 _ _ _ Shared01.fact1123 fact2160 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1103 fact2159 («conditional_rule.sum-functionally-hausdorff» (X
    := (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : RegularSpace TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2151 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : RegularSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1091 fact2163 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ParacompactSpace TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2151 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : NormalSpace TopologyByExample.FiniteSupportSequences :=
  propLogic5 _ _ _ fact2165 fact2152 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.FiniteSupportSequences)))

private theorem fact2167 : R0Space TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2163 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : CompletelyRegularSpace TopologyByExample.FiniteSupportSequences :=
  propLogic5 _ _ _ fact2166 fact2167 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : CompletelyRegularSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1092 fact2168 («conditional_rule.sum-completely-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : NormalSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1111 fact2166 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : PerfectlyNormalSpace TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2151 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : CompletelyNormalSpace TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2171 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : CompletelyNormalSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1090 fact2172 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : PerfectlyNormalSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1096 fact2171 («conditional_rule.sum-perfectly-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

private theorem condition2175 : Nonempty TopologyByExample.FiniteSupportSequences := by
  have h4550 : Nonempty TopologyByExample.FiniteSupportSequences := inferInstance
  exact h4550

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(PreconnectedSpace (sp62)) :=
  have _h4549 : Nonempty unitInterval := condition1013
  have _h4551 : Nonempty TopologyByExample.FiniteSupportSequences := condition2175
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h4554 : Nonempty unitInterval := condition1013
  have _h4555 : Nonempty TopologyByExample.FiniteSupportSequences := condition2175
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2177 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.FiniteSupportSequences :=
    TopologyByExample.FiniteSupportSequences.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : LocallyPathConnectedSpace TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2179 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : LocallyConnectedSpace TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2180 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : LocallyConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1109 fact2181 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : LocallyPathConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1110 fact2180 («conditional_rule.sum-locally-path-connected» (X
    := (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : TopologyByExample.LocallyArcConnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1081 fact2179 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact2176 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.FiniteSupportSequences :=
    TopologyByExample.FiniteSupportSequences.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.FiniteSupportSequences :=
  propLogic4 _ _ fact2186 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

private theorem fact2188 : ¬(¬ IsMeagre (Set.univ : Set TopologyByExample.FiniteSupportSequences))
    := TopologyByExample.FiniteSupportSequences.not_secondCategory

private theorem fact2189 : ¬(TopologyByExample.HasIsolatedPoint
    TopologyByExample.FiniteSupportSequences) :=
  propLogic0 _ _ fact2188 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (TopologyByExample.FiniteSupportSequences)))

private theorem fact2190 : ¬(Subsingleton TopologyByExample.FiniteSupportSequences) :=
  have _h4579 : Nonempty TopologyByExample.FiniteSupportSequences := condition2175
  propLogic1 _ _ fact2189 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-has-isolated-point» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.FiniteSupportSequences) :=
  propLogic48 _ _ _ fact2187 fact2190 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ fact2191 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact2156 fact2192 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h4585 : Nonempty unitInterval := condition1013
  have _h4586 : Nonempty TopologyByExample.FiniteSupportSequences := condition2175
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : PreconnectedSpace TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2187 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(TotallyDisconnectedSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic9 _ _ _ fact2195 fact2190 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic93 _ _ _ fact2196 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TotallySeparatedSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic1 _ _ fact2196 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic93 _ _ _ fact2198 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(ZeroDimensionalSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic48 _ _ _ fact2154 fact2198 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic93 _ _ _ fact2200 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

private theorem fact2202 : ¬(BaireSpace TopologyByExample.FiniteSupportSequences) :=
  have _h4605 : Nonempty TopologyByExample.FiniteSupportSequences := condition2175
  propLogic0 _ _ fact2188 (fun _ ↦ «conditional_rule.baire-nonempty-implies-second-category» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.FiniteSupportSequences) :=
  propLogic1 _ _ fact2202 (fun _ ↦ «conditional_rule.scattered-implies-baire» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic93 _ _ _ fact2203 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

private theorem fact2205 : ¬(WeaklyLocallyCompactSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic27 _ _ _ fact2163 fact2202 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-baire» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(DiscreteTopology TopologyByExample.FiniteSupportSequences) :=
  propLogic0 _ _ fact2205 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(DiscreteTopology (sp62)) :=
  propLogic93 _ _ _ fact2206 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologicalSpace.MetrizableSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1086 fact2151 («conditional_rule.sum-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.FiniteSupportSequences) :=
  propLogic1 _ _ fact2202 (fun _ ↦ «conditional_rule.completely-metrizable-implies-baire» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic93 _ _ _ fact2209 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.FiniteSupportSequences)))

private theorem fact2211 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2171 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.FiniteSupportSequences :=
  propLogic3 _ _ fact2211 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1098 fact2212 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

private theorem fact2214 : ¬(CountablyCompactSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic39 _ _ _ fact2163 fact2202 (fun _ _ ↦
    «conditional_rule.countably-compact-regular-implies-baire» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(CompactSpace TopologyByExample.FiniteSupportSequences) :=
  propLogic0 _ _ fact2214 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(CompactSpace (sp62)) :=
  propLogic93 _ _ _ fact2215 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ParacompactSpace (sp62) :=
  propLogic137 _ _ _ Shared01.fact1112 fact2165 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.FiniteSupportSequences) :=
  propLogic66 _ _ _ fact2186 fact2190 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.FiniteSupportSequences) :=
  propLogic1 _ _ fact2218 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.FiniteSupportSequences) :=
  propLogic66 _ _ _ fact2159 fact2190 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.FiniteSupportSequences)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ErdosNormExtension) :=
  propLogic0 _ _ fact1903 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ErdosNormExtension) :=
  propLogic0 _ _ fact1901 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ErdosNormExtension) :=
  propLogic1 _ _ fact2222 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ErdosNormExtension)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : TopologyByExample.HasClosedPoint (sp74) :=
  have _h4649 : Nonempty (sp74) := condition1388
  propLogic3 _ _ Shared00.fact301 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(T0Space (sp45)) :=
  propLogic47 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(T1Space (sp45)) :=
  propLogic1 _ _ fact2225 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(T2Space (sp45)) :=
  propLogic1 _ _ fact2226 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(T25Space (sp45)) :=
  propLogic1 _ _ fact2227 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic0 _ _ fact2228 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : RegularSpace (sp45) :=
  propLogic81 _ _ _ fact2224 Shared00.fact311 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : CompletelyRegularSpace (sp45) :=
  propLogic61 _ _ _ fact2224 Shared00.fact294
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : NormalSpace (sp45) :=
  propLogic81 _ _ _ fact2224 Shared00.fact308 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (sp74)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04
