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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

private theorem fact2169 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic47 _ _ Shared01.fact757
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic93 _ _ _ fact2169 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic0 _ _ fact2162 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic8 _ _ _ fact2166 fact2163 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  have _h4682 : Nonempty TopologyByExample.OverlappingInterval := condition931
  have _h4683 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) := condition2161
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2174 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic47 _ _ Shared01.fact757
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic93 _ _ _ fact2174 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2176 : ¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2174 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic93 _ _ _ fact2176 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2178 : ¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic1 _ _ fact2146 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic93 _ _ _ fact2178 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2180 : ¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic47 _ _ Shared01.fact757 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic93 _ _ _ fact2180 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2182 : ¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2139 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic93 _ _ _ fact2182 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2184 : ¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2180 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(DiscreteTopology (sp20)) :=
  propLogic93 _ _ _ fact2184 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2186 : ¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2145 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic93 _ _ _ fact2186 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2188 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) :=
  propLogic0 _ _ fact2186 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic93 _ _ _ fact2188 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2190 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval)) :=
  propLogic43 _ _ _ Shared01.fact757 Shared01.fact750
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic137 _ _ _ Shared01.fact750 fact2190 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2192 : CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) :=
  propLogic43 _ _ _ Shared01.fact757 Shared01.fact736
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : CompactSpace (sp20) :=
  propLogic137 _ _ _ Shared01.fact736 fact2192 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

private theorem fact2194 : ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)) :=
  propLogic45 _ _ _ Shared01.fact757 Shared01.fact762
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ParacompactSpace (sp20) :=
  propLogic137 _ _ _ Shared01.fact762 fact2194 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : T0Space (sp37) :=
  propLogic178 _ _ Shared02.fact787 Shared02.fact787 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : T1Space (sp37) :=
  propLogic178 _ _ Shared02.fact788 Shared02.fact788 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T2Space (sp37)) :=
  propLogic179 _ _ Shared02.fact743 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T25Space (sp37)) :=
  propLogic179 _ _ Shared02.fact766 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact767 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(RegularSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact781 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact759 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(NormalSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact772 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact754 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact777 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(PreconnectedSpace (sp37)) :=
  have _h4750 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  have _h4751 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h4754 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  have _h4755 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact2207 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : LocallyConnectedSpace (sp37) :=
  propLogic178 _ _ Shared02.fact771 Shared02.fact771 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : LocallyPathConnectedSpace (sp37) :=
  propLogic178 _ _ Shared02.fact770 Shared02.fact770 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact769 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact2206 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact792 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic12 _ _ _ fact2197 fact2213 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h4772 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  have _h4773 : Nonempty TopologyByExample.OpcHewittStarDoubledCircle := condition1252
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact789 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact794 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact796 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact786 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(DiscreteTopology (sp37)) :=
  propLogic179 _ _ Shared02.fact765 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact744 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic179 _ _ Shared02.fact745 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic178 _ _ Shared02.fact764 Shared02.fact764 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : CompactSpace (sp37) :=
  propLogic178 _ _ Shared02.fact741 Shared02.fact741 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ParacompactSpace (sp37) :=
  propLogic178 _ _ Shared02.fact773 Shared02.fact773 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(T0Space (sp46)) :=
  propLogic47 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(T1Space (sp46)) :=
  propLogic1 _ _ fact2226 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp46)))

private theorem fact2228 : WeaklyLocallyCompactSpace TopologyByExample.OpcHewittTelophase :=
  propLogic4 _ _ fact1445 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem fact2229 : WeaklyLocallyCompactSpace (sp46) :=
  propLogic45 _ _ _ fact1378 fact2228
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(RegularSpace (sp46)) :=
  propLogic46 _ _ _ fact1378 fact1392 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(T2Space (sp46)) :=
  propLogic39 _ _ _ fact2229 fact2230 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(T25Space (sp46)) :=
  propLogic1 _ _ fact2231 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic0 _ _ fact2232 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic44 _ _ _ fact1378 fact1394 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(NormalSpace (sp46)) :=
  propLogic46 _ _ _ fact1378 fact1396 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic44 _ _ _ fact1378 fact1398 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic46 _ _ _ fact1378 fact1400 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : PreconnectedSpace (sp46) :=
  propLogic43 _ _ _ fact1378 fact1403 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : TopologyByExample.PathPreconnectedSpace (sp46) :=
  propLogic45 _ _ _ fact1378 fact1408 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic44 _ _ _ fact1378 fact1411 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : LocallyConnectedSpace (sp46) :=
  propLogic45 _ _ _ fact1378 fact1581 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : LocallyPathConnectedSpace (sp46) :=
  propLogic45 _ _ _ fact1378 fact1407
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic47 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic24 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact2244 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic47 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic47 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic0 _ _ fact2247 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic1 _ _ fact2231 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic47 _ _ fact1378 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic0 _ _ fact2226 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact2250 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2230 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2253 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic43 _ _ _ fact1378 fact1448
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : CompactSpace (sp46) :=
  propLogic43 _ _ _ fact1378 fact1445 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ParacompactSpace (sp46) :=
  propLogic45 _ _ _ fact1378 fact1453 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : T0Space (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1119 Shared02.fact787
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : T1Space (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1105 Shared02.fact788
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(T2Space (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact743
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(T25Space (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact766
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact767
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(RegularSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact781
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact759
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(NormalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact772
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact754
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact777
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : PreconnectedSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1094 Shared02.fact761
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1113 Shared02.fact774
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : TopologyByExample.ArcConnectedSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1080 Shared02.fact740
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : LocallyConnectedSpace (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1109 Shared02.fact771
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : LocallyPathConnectedSpace (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1110 Shared02.fact770
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  have _h4892 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := condition1289
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1094 Shared02.fact761
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact2274 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact792
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact789
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact794
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact796
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact786
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(DiscreteTopology (sp36)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact765
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact744
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared02.fact745
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1098 Shared02.fact764
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : CompactSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1085 Shared02.fact741
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ParacompactSpace (sp36) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact768 Shared01.fact1112 Shared02.fact773
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : T0Space (sp54) :=
  propLogic105 _ _ Shared01.fact755 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(T1Space (sp54)) :=
  propLogic107 _ _ Shared01.fact764 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(T2Space (sp54)) :=
  propLogic32 _ _ Shared01.fact765 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(T25Space (sp54)) :=
  propLogic107 _ _ Shared01.fact769 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic107 _ _ Shared01.fact754 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(RegularSpace (sp54)) :=
  propLogic32 _ _ Shared01.fact738 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic107 _ _ Shared01.fact745 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(NormalSpace (sp54)) :=
  propLogic32 _ _ Shared01.fact761 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic32 _ _ Shared01.fact744 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic13 _ _ Shared01.fact763 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : PreconnectedSpace (sp54) :=
  propLogic3 _ _ fact2298 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : TopologyByExample.ArcConnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : LocallyConnectedSpace (sp54) :=
  propLogic4 _ _ Shared01.fact759 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : LocallyPathConnectedSpace (sp54) :=
  propLogic18 _ _ Shared01.fact760 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : TopologyByExample.LocallyArcConnectedSpace (sp54) :=
  propLogic18 _ _ Shared01.fact730 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  have _h4953 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact2304 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h4958 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact2289 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic1 _ _ fact2289 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic1 _ _ fact2290 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h4967 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h4970 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic32 _ _ Shared01.fact739 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(DiscreteTopology (sp54)) :=
  propLogic0 _ _ fact2312 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic32 _ _ Shared01.fact740
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic105 _ _ Shared01.fact750 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : CompactSpace (sp54) :=
  have _h4981 : Nonempty TopologyByExample.OverlappingInterval := condition931
  propLogic4 _ _ Shared01.fact736 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ParacompactSpace (sp54) :=
  propLogic14 _ _ Shared01.fact762 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(T0Space (sp68)) :=
  have _h4986 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h4987 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (WithTopology (ℝ) ⊤)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(T1Space (sp68)) :=
  have _h4990 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h4991 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (WithTopology (ℝ) ⊤)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(T2Space (sp68)) :=
  have _h4994 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h4995 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X := (WithTopology (ℝ) ⊤)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(T25Space (sp68)) :=
  have _h4998 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h4999 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X := (WithTopology (ℝ)
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  have _h5002 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5003 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(RegularSpace (sp68)) :=
  have _h5006 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5007 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact801 («conditional_rule.product-regular» (X := (WithTopology (ℝ)
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(CompletelyRegularSpace (sp68)) :=
  have _h5010 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5011 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact764 («conditional_rule.product-completely-regular» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(NormalSpace (sp68)) :=
  have _h5014 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ Shared03.fact762 («conditional_rule.product-normal-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(CompletelyNormalSpace (sp68)) :=
  have _h5017 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ Shared03.fact763 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(PerfectlyNormalSpace (sp68)) :=
  have _h5020 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  propLogic28 _ _ Shared03.fact799 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : PreconnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared00.fact439 Shared03.fact766 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h5025 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5026 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X := (WithTopology
    (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2329 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(LocallyConnectedSpace (sp68)) :=
  have _h5031 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5032 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(LocallyPathConnectedSpace (sp68)) :=
  have _h5035 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5036 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2332 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic194 _ _ _ Shared02.fact876 Shared03.fact752
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology (ℝ) ⊤)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact2334 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : TopologyByExample.StronglyConnectedSpace (sp68) :=
  propLogic49 _ _ _ Shared02.fact1139 Shared03.fact765 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  have _h5047 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5048 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(TotallyDisconnectedSpace (sp68)) :=
  have _h5051 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5052 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TotallySeparatedSpace (sp68)) :=
  have _h5055 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5056 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h5059 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5060 : Nonempty (OnePoint ℚ) := condition2
  propLogic93 _ _ _ Shared03.fact811 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  have _h5063 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5064 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X := (WithTopology (ℝ)
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(DiscreteTopology (sp68)) :=
  have _h5067 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared02.fact877 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  have _h5070 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5071 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X := (WithTopology (ℝ)
    ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  have _h5074 : Nonempty (WithTopology (ℝ) ⊤) := condition898
  have _h5075 : Nonempty (OnePoint ℚ) := condition2
  propLogic68 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic95 _ _ _ _ _ Shared00.fact428 Shared03.fact769
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology (ℝ) ⊤)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : CompactSpace (sp68) :=
  propLogic49 _ _ _ Shared00.fact428 Shared03.fact754 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (WithTopology (ℝ) ⊤)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ParacompactSpace (sp68) :=
  propLogic101 _ _ _ Shared00.fact428 Shared03.fact796
    («conditional_rule.product-compact-paracompact» (X := (WithTopology (ℝ) ⊤)) (Y := (OnePoint
    ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : T0Space (sp67) :=
  propLogic5 _ _ _ Shared01.fact103 Shared03.fact806 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : T1Space (sp67) :=
  propLogic5 _ _ _ Shared01.fact95 Shared03.fact767 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

private theorem condition2350 : Nonempty (CofiniteTopology ℝ) := by
  have h5089 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h5090 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h5089
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h5090
  have h5091 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h5089
    let h_uncountable := h5090
    exact (inferInstance))
  let : Infinite ℝ := h5091
  have h5088 : Nonempty (CofiniteTopology ℝ) := (by
    let X := ℝ
    let h_continuum := h5089
    let h_uncountable := h5090
    let h_infinite := h5091
    exact (inferInstance))
  exact h5088

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(T2Space (sp67)) :=
  have _h5092 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5093 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(T25Space (sp67)) :=
  have _h5096 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5097 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  have _h5100 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5101 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(RegularSpace (sp67)) :=
  have _h5104 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5105 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(CompletelyRegularSpace (sp67)) :=
  have _h5108 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5109 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(NormalSpace (sp67)) :=
  have _h5112 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(CompletelyNormalSpace (sp67)) :=
  have _h5115 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(PerfectlyNormalSpace (sp67)) :=
  have _h5118 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : PreconnectedSpace (sp67) :=
  propLogic5 _ _ _ Shared01.fact107 Shared03.fact766 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h5123 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5124 : Nonempty (OnePoint ℚ) := condition2
  propLogic97 _ _ _ Shared03.fact798 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact2360 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(LocallyConnectedSpace (sp67)) :=
  have _h5129 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5130 : Nonempty (OnePoint ℚ) := condition2
  propLogic97 _ _ _ Shared03.fact795 («conditional_rule.product-locally-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(LocallyPathConnectedSpace (sp67)) :=
  have _h5133 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5134 : Nonempty (OnePoint ℚ) := condition2
  propLogic97 _ _ _ Shared03.fact792 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact2363 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared03.fact752
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact2365 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic5 _ _ _ Shared01.fact94 Shared03.fact765 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  have _h5145 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5146 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h5149 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5150 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h5153 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5154 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h5157 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5158 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  have _h5161 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5162 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(DiscreteTopology (sp67)) :=
  have _h5165 : Nonempty (OnePoint ℚ) := condition2
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  have _h5168 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5169 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  have _h5172 : Nonempty (CofiniteTopology ℝ) := condition2350
  have _h5173 : Nonempty (OnePoint ℚ) := condition2
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic99 _ _ _ _ _ Shared01.fact89 Shared03.fact769
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℝ)) (Y
    := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : CompactSpace (sp67) :=
  propLogic5 _ _ _ Shared01.fact89 Shared03.fact754 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℝ)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ParacompactSpace (sp67) :=
  propLogic101 _ _ _ Shared01.fact89 Shared03.fact796
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℝ)) (Y := (OnePoint
    ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : T0Space (sp31) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact538 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(T1Space (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(T2Space (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(T25Space (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(RegularSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(NormalSpace (sp31)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared01.fact761
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : PreconnectedSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact530 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact529 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2395 : ¬(TopologyByExample.UltraconnectedSpace (sp31)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared01.fact742
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic141 _ _ _ _ fact2390 fact2393 fact2395 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp31)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic175 _ _ _ _ fact2380 fact2396 fact2387 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp31))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : TopologyByExample.StronglyConnectedSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact536 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(DiscreteTopology (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact533 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : CompactSpace (sp31) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact522 Shared01.fact736
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ParacompactSpace (sp31) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared01.fact757 Shared02.fact545 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : T0Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact1378 fact819 fact1380 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : T1Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact1378 fact821 fact1383 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(T2Space (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact823 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(T25Space TopologyByExample.OpcHewittCondensedComb) :=
  propLogic19 _ _ _ Shared03.fact745 («conditional_rule.one-point-compactification-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(T25Space (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2413 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic0 _ _ fact2413 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact1378 fact2415
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(RegularSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2047 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact1378 fact2052
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(NormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact746 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact728
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2056
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : PreconnectedSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact730 fact1403
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact748 fact1408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact1378 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(LocallyConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact739
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact740
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact1417
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h5280 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact730 fact1403 fact1420
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact2428 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : TopologyByExample.StronglyConnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact729 fact1402
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact842
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(TotallyDisconnectedSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact272
    («conditional_rule.one-point-compactification-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2432
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TotallySeparatedSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact273 («conditional_rule.one-point-compactification-totally-separated»
    (X := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2434
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(ZeroDimensionalSpace TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact275 («conditional_rule.one-point-compactification-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2436
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic13 _ _ Shared01.fact271 («conditional_rule.one-point-compactification-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2438 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(DiscreteTopology TopologyByExample.OpcHewittCondensedComb) :=
  propLogic32 _ _ Shared01.fact250 («conditional_rule.one-point-compactification-not-discrete» (X
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(DiscreteTopology (sp23)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact1378 fact2440 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic0 _ _ fact823 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact1378 fact2442 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic0 _ _ fact2442 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact1378 fact2444
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact733 fact1448
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : CompactSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact719 fact1445
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ParacompactSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact1378 Shared03.fact747 fact1453
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem condition2449 : Nonempty TopologyByExample.OpcHewittCondensedComb := by
  have h5324 : Nonempty TopologyByExample.OpcHewittCondensedComb := inferInstance
  exact h5324

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(T0Space (sp57)) :=
  have _h5323 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5325 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(T1Space (sp57)) :=
  have _h5328 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5329 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(T2Space (sp57)) :=
  have _h5332 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5333 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(T25Space (sp57)) :=
  have _h5336 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5337 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h5340 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5341 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(RegularSpace (sp57)) :=
  have _h5344 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5345 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic93 _ _ _ fact2047 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h5348 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5349 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic93 _ _ _ fact2052 («conditional_rule.product-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(NormalSpace (sp57)) :=
  have _h5352 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ Shared03.fact746 («conditional_rule.product-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(CompletelyNormalSpace (sp57)) :=
  have _h5355 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ Shared03.fact728 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h5358 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ fact2056 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : PreconnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact615 Shared03.fact730 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact634 Shared03.fact748 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : TopologyByExample.ArcConnectedSpace (sp57) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared03.fact718 fact842
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(LocallyConnectedSpace (sp57)) :=
  have _h5367 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5368 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic93 _ _ _ Shared03.fact739 («conditional_rule.product-locally-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(LocallyPathConnectedSpace (sp57)) :=
  have _h5371 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5372 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic93 _ _ _ Shared03.fact740 («conditional_rule.product-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact2464 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp57)))

private theorem fact2466 : ¬(Subsingleton TopologyByExample.OpcHewittCondensedComb) :=
  propLogic1 _ _ fact2440 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic194 _ _ _ Shared03.fact597 fact2466
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact2467 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact624 Shared03.fact729 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h5385 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5386 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h5389 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5390 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h5393 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5394 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h5397 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5398 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic93 _ _ _ fact2436 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h5401 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5402 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(DiscreteTopology (sp57)) :=
  have _h5405 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h5408 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5409 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h5412 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5413 : Nonempty TopologyByExample.OpcHewittCondensedComb := condition2449
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared03.fact733
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : CompactSpace (sp57) :=
  propLogic49 _ _ _ Shared03.fact689 Shared03.fact719 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ParacompactSpace (sp57) :=
  propLogic101 _ _ _ Shared03.fact689 Shared03.fact747
    («conditional_rule.product-compact-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittCondensedComb) :=
  propLogic12 _ _ _ fact821 fact842 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : T0Space (sp16) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact755 Shared02.fact840
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(T1Space (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact841
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(T2Space (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact842
    («conditional_rule.wedge-t2» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(T25Space (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact846
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact817
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(RegularSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact835
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact812
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(NormalSpace (sp16)) :=
  propLogic149 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact761
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact811
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact834
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : PreconnectedSpace (sp16) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact747 Shared02.fact813
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact746 Shared02.fact833
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact802
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : LocallyConnectedSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact759 Shared02.fact827
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact829
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact825
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic8 _ _ _ fact2495 fact2496 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic175 _ _ _ _ fact2483 fact2498 fact2490 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp16))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : TopologyByExample.StronglyConnectedSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact752 Shared02.fact838
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact844
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact843
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact845
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact847
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact837
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(DiscreteTopology (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact816
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact830
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared02.fact804
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact750 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : CompactSpace (sp16) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact736 Shared02.fact803
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ParacompactSpace (sp16) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared02.fact818 Shared01.fact762 Shared02.fact832
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 fact1562 fact1380 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : T1Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 fact1565 fact1383 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(T2Space TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic19 _ _ _ Shared03.fact195 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(T2Space (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2514 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(T25Space TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic19 _ _ _ Shared03.fact195 («conditional_rule.one-point-compactification-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(T25Space (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2516 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic0 _ _ fact2516 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact1378 fact2518
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(RegularSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact743
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(CompletelyRegularSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact194
    («conditional_rule.one-point-compactification-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact1378 fact2521
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(NormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact740 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact725
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(PerfectlyNormalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact217 («conditional_rule.one-point-compactification-perfectly-normal»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2525
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact727 fact1403
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact742 fact1408
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact1378 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : LocallyConnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact736 fact1581
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact737
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact1586
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h5526 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact727 fact1403 fact1590
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact2533 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : TopologyByExample.StronglyConnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact726 fact1402
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact1589
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TotallyDisconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact221
    («conditional_rule.one-point-compactification-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2537
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallySeparatedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact222 («conditional_rule.one-point-compactification-totally-separated»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2539
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(ZeroDimensionalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact205 («conditional_rule.one-point-compactification-zero-dimensional»
    (X := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2541
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic13 _ _ Shared03.fact218 («conditional_rule.one-point-compactification-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2543 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(DiscreteTopology TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic32 _ _ Shared03.fact196 («conditional_rule.one-point-compactification-not-discrete» (X
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(DiscreteTopology (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact1378 fact2545 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic0 _ _ fact2514 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact1378 fact2547 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic8 _ _ _ Shared00.fact736 Shared00.fact737 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact1378 fact2549
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact730 fact1448
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : CompactSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact717 fact1445
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ParacompactSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact1378 Shared00.fact741 fact1453
    («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

private theorem condition2554 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := by
  have h5570 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := inferInstance
  exact h5570

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(T0Space (sp50)) :=
  have _h5569 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5571 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(T1Space (sp50)) :=
  have _h5574 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5575 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(T2Space (sp50)) :=
  have _h5578 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5579 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(T25Space (sp50)) :=
  have _h5582 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5583 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  have _h5586 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5587 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(RegularSpace (sp50)) :=
  have _h5590 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5591 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic93 _ _ _ Shared00.fact743 («conditional_rule.product-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(CompletelyRegularSpace (sp50)) :=
  have _h5594 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5595 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic93 _ _ _ fact2521 («conditional_rule.product-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(NormalSpace (sp50)) :=
  have _h5598 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ Shared00.fact740 («conditional_rule.product-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(CompletelyNormalSpace (sp50)) :=
  have _h5601 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ Shared00.fact725 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(PerfectlyNormalSpace (sp50)) :=
  have _h5604 : Nonempty (WithTopology Bool ⊤) := condition33
  propLogic28 _ _ fact2525 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : PreconnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact615 Shared00.fact727 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact634 Shared00.fact742 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : TopologyByExample.ArcConnectedSpace (sp50) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared00.fact716 fact1589
    («conditional_rule.product-ultraconnected-arc-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : LocallyConnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact631 Shared00.fact736 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(LocallyPathConnectedSpace (sp50)) :=
  have _h5615 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5616 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic93 _ _ _ Shared00.fact737 («conditional_rule.product-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact2569 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp50)))

private theorem fact2571 : ¬(Subsingleton TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic1 _ _ fact2545 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic194 _ _ _ Shared03.fact597 fact2571
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact2572 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TopologyByExample.StronglyConnectedSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact624 Shared00.fact726 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  have _h5629 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5630 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(TotallyDisconnectedSpace (sp50)) :=
  have _h5633 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5634 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(TotallySeparatedSpace (sp50)) :=
  have _h5637 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5638 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h5641 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5642 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic93 _ _ _ fact2541 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  have _h5645 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5646 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(DiscreteTopology (sp50)) :=
  have _h5649 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  have _h5652 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5653 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  have _h5656 : Nonempty (WithTopology Bool ⊤) := condition33
  have _h5657 : Nonempty TopologyByExample.OpcHewittCondensedBernsteinCone := condition2554
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared00.fact730
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : CompactSpace (sp50) :=
  propLogic49 _ _ _ Shared03.fact689 Shared00.fact717 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ParacompactSpace (sp50) :=
  propLogic101 _ _ _ Shared03.fact689 Shared00.fact741
    («conditional_rule.product-compact-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : T0Space (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact755 Shared03.fact942
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(T1Space (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact943
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(T2Space (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact944
    («conditional_rule.wedge-t2» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(T25Space (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact948
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact921
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(RegularSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact932
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact916
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(NormalSpace (sp15)) :=
  propLogic149 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact761
    («conditional_rule.wedge-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic111 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact931
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : PreconnectedSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact747 Shared03.fact917
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact746 Shared03.fact930
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : TopologyByExample.ArcConnectedSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact729 Shared03.fact911
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : LocallyConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact759 Shared03.fact925
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact926
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact924
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic8 _ _ _ fact2599 fact2600 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic175 _ _ _ _ fact2587 fact2602 fact2594 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp15))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : TopologyByExample.StronglyConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact752 Shared03.fact939
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact946
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact945
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact947
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact949
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact938
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(DiscreteTopology (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact920
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact927
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared03.fact914
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact750 Shared03.fact919
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : CompactSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact736 Shared03.fact912
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ParacompactSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 Shared03.fact922 Shared01.fact762 Shared03.fact929
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) :=
  propLogic12 _ _ _ fact1565 fact1589 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(T0Space (sp28)) :=
  propLogic23 _ _ fact675 («conditional_rule.open-extension-t0» (X := (sp47)))

private theorem condition2618 : Nonempty (sp47) := by
  have h5730 : Nonempty (sp47) := inferInstance
  exact h5730

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(T1Space (sp28)) :=
  have _h5731 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(T2Space (sp28)) :=
  have _h5734 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(T25Space (sp28)) :=
  have _h5737 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  have _h5740 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(RegularSpace (sp28)) :=
  have _h5743 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(CompletelyRegularSpace (sp28)) :=
  have _h5746 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : NormalSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic23 _ _ Shared01.fact1067 («conditional_rule.open-extension-completely-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(PerfectlyNormalSpace (sp28)) :=
  have _h5753 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : PreconnectedSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : TopologyByExample.ArcConnectedSpace (sp28) :=
  propLogic56 _ _ _ fact713 fact716
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : LocallyConnectedSpace (sp28) :=
  propLogic26 _ _ Shared01.fact1073 («conditional_rule.open-extension-locally-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic23 _ _ Shared01.fact1074 («conditional_rule.open-extension-locally-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic63 _ _ _ fact714 («conditional_rule.open-extension-locally-arc-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic223 _ _ _ Shared01.fact1070 fact696
    («conditional_rule.open-extension-biconnected-reflection» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic62 _ _ fact717 («conditional_rule.open-extension-dispersion-point» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : TopologyByExample.StronglyConnectedSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  have _h5774 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(TotallyDisconnectedSpace (sp28)) :=
  have _h5777 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TotallySeparatedSpace (sp28)) :=
  have _h5780 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(ZeroDimensionalSpace (sp28)) :=
  have _h5783 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic23 _ _ fact720 («conditional_rule.open-extension-scattered» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(DiscreteTopology (sp28)) :=
  have _h5788 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  have _h5791 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  have _h5794 : Nonempty (sp47) := condition2618
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp47)))

private theorem fact2645 : TopologyByExample.CountablyParacompactSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic3 _ _ fact2645 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : CompactSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ParacompactSpace (sp28) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : T0Space (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact787 fact1380
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : T1Space (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact788 fact1383
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(T2Space (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact743 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(T25Space (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact766
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact767
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(RegularSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact781
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact759
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(NormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact772 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact754
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact777
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : PreconnectedSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact761 fact1403
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact774 fact1408
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle))
    (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared02.fact768 fact1378 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : LocallyConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact771 fact1581
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : LocallyPathConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact770 fact1407
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h5837 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact761 fact1403 fact1761
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact2665 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : TopologyByExample.StronglyConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact760 fact1402
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact792
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact789
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact794
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact796
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact786
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(DiscreteTopology (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact765
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact744
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact745
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact764 fact1448
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : CompactSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact741 fact1445
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ParacompactSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1378 Shared02.fact773 fact1453
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (TopologyByExample.OpcHewittTelophase)))

private theorem fact2679 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

private theorem fact2680 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  propLogic13 _ _ Shared02.fact395 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(T0Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2680 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem condition2682 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)) := by
  have h5873 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := inferInstance
  exact h5873

private theorem fact2683 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5874 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ¬(T1Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2683 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2685 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5879 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : ¬(T2Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2685 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2687 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5884 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(T25Space (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2687 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2689 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) :=
  have _h5889 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact2679 Shared01.fact757 fact2689
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2691 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5894 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(RegularSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2691 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2693 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5899 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact2679 Shared01.fact757 fact2693
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(NormalSpace (sp10)) :=
  propLogic74 _ _ _ _ _ fact2679 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2696 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  propLogic13 _ _ Shared02.fact388 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact2679 Shared01.fact757 fact2696
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2698 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5910 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2698
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2700 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact2679 Shared01.fact757 fact2700 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2702 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact2679 Shared01.fact757 fact2702 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2704 : TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic91 _ _ _ Shared02.fact386 Shared02.fact397
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : TopologyByExample.ArcConnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact2679 Shared01.fact757 fact2704 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2706 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic14 _ _ Shared02.fact393 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : LocallyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact2679 Shared01.fact757 fact2706 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2708 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic14 _ _ Shared02.fact394 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : LocallyPathConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact2679 Shared01.fact757 fact2708 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2710 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) :=
  propLogic129 _ _ _ Shared02.fact389 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2710
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic196 _ _ _ fact2681 fact2697 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp10)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact2712 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

private theorem fact2714 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : TopologyByExample.StronglyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact2679 Shared01.fact757 fact2714 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2716 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) :=
  have _h5947 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2716
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2718 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5952 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2718
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2720 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5957 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2720
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2722 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5962 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2722
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2724 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  propLogic13 _ _ Shared02.fact396 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2724 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2726 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5971 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ fact2679 Shared01.fact757 fact2726 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2728 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) :=
  have _h5976 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ fact2679 Shared01.fact757 fact2728 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact2730 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))) :=
  have _h5981 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))
    := condition2682
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ fact2679 Shared01.fact757 fact2730
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2732 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

private theorem fact2733 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) :=
  propLogic3 _ _ fact2732 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact2679 Shared01.fact757 fact2733 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2735 : CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : CompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ fact2679 Shared01.fact757 fact2735 Shared01.fact736
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2737 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ParacompactSpace (sp10) :=
  propLogic72 _ _ _ _ _ fact2679 Shared01.fact757 fact2737 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) :=
  propLogic12 _ _ _ Shared02.fact788 Shared02.fact792 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(T0Space (sp17)) :=
  propLogic74 _ _ _ _ _ fact1378 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(T1Space (sp17)) :=
  propLogic74 _ _ _ _ _ fact1378 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(T2Space (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1386 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(T25Space (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(RegularSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1392 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1394
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(NormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1396 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1398
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1400
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : PreconnectedSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact1378 Shared00.fact782 fact1403 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1408 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : LocallyConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1581 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : LocallyPathConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1407 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : TopologyByExample.LocallyArcConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1406 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h6033 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ fact1378 Shared00.fact782 fact1403 Shared00.fact777 Shared00.fact786
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact2756 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : TopologyByExample.StronglyConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1402 fact1486
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1429
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1431
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1433
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1435
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1437 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(DiscreteTopology (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1439 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared00.fact782 fact1441 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared00.fact782 fact1443
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact1378 Shared00.fact782 fact1448 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : CompactSpace (sp17) :=
  propLogic70 _ _ _ _ _ fact1378 Shared00.fact782 fact1445 Shared00.fact769
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ParacompactSpace (sp17) :=
  propLogic72 _ _ _ _ _ fact1378 Shared00.fact782 fact1453 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : T0Space (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1380 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : ¬(T1Space (sp26)) :=
  propLogic74 _ _ _ _ _ fact1378 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(T2Space (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1386 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ¬(T25Space (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1388 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1390
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(RegularSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1392 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1394
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(NormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1396 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1398
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1400
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : PreconnectedSpace (sp26) :=
  propLogic70 _ _ _ _ _ fact1378 Shared01.fact757 fact1403 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1408 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1411 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : LocallyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1581 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : LocallyPathConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1407 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : TopologyByExample.LocallyArcConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1406 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h6094 : Nontrivial TopologyByExample.OpcHewittTelophase := condition1424
  propLogic69 _ _ _ _ _ _ fact1378 Shared01.fact757 fact1403 Shared01.fact747 Shared01.fact758
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact2786 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : TopologyByExample.StronglyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1402 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1429
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1431
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpcHewittTelophase)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1433
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1435
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1437 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(DiscreteTopology (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1439 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic73 _ _ _ _ _ fact1378 Shared01.fact757 fact1441 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittTelophase)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic114 _ _ _ _ _ fact1378 Shared01.fact757 fact1443
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ fact1378 Shared01.fact757 fact1448 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpcHewittTelophase))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : CompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ fact1378 Shared01.fact757 fact1445 Shared01.fact736
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : ParacompactSpace (sp26) :=
  propLogic72 _ _ _ _ _ fact1378 Shared01.fact757 fact1453 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittTelophase)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittTelophase) :=
  propLogic12 _ _ _ fact1383 fact1429 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittTelophase) :=
  propLogic12 _ _ _ fact1383 fact1429 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : T0Space (sp61) :=
  propLogic160 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1003 Shared03.fact806
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(T1Space (sp61)) :=
  propLogic162 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(T2Space (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact807
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : ¬(T25Space (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact772
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact773
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : ¬(RegularSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact801
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact764
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : ¬(NormalSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact762
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact763
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact799
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : PreconnectedSpace (sp61) :=
  propLogic161 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1020 Shared03.fact766
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact798
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact753
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact795
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact792
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact793
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : TopologyByExample.HasDispersionPoint (sp61) :=
  propLogic250 _ _ _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1038 Shared03.fact767
    Shared01.fact1022 Shared03.fact787 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop))
    (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : TopologyByExample.BiconnectedSpace (sp61) :=
  propLogic3 _ _ fact2818 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : TopologyByExample.StronglyConnectedSpace (sp61) :=
  propLogic160 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1034 Shared03.fact765
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic162 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact808
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact810
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact811
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact805
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : ¬(DiscreteTopology (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact771
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic163 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact756
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic165 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared03.fact757
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic161 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1025 Shared03.fact769
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : CompactSpace (sp61) :=
  propLogic161 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1012 Shared03.fact754
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ParacompactSpace (sp61) :=
  propLogic160 _ _ _ _ _ Shared01.fact1029 Shared03.fact776 Shared01.fact1032 Shared03.fact796
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y := (OnePoint ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : TopologyByExample.BiconnectedSpace (OnePoint ℚ) :=
  propLogic3 _ _ Shared03.fact787 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (OnePoint ℚ)))

private theorem fact2833 : TopologyByExample.RigidSpace Unit :=
    TopologyByExample.PolishSpaces.rigid_of_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : T0Space Unit :=
  propLogic4 _ _ fact2833 (fun _ ↦ «conditional_rule.rigid-implies-t0» (X := (Unit)))

private theorem fact2835 : TopologyByExample.CWComplexSpace Unit :=
    TopologyByExample.CWManifolds.unit_cwComplexSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : T2Space Unit :=
  propLogic4 _ _ fact2835 (fun _ ↦ «conditional_rule.cw-complex-implies-t2» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : T1Space Unit :=
  propLogic3 _ _ fact2836 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (Unit)))

private theorem fact2838 : Subsingleton Unit := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : DiscreteTopology Unit :=
  propLogic3 _ _ fact2838 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : ZeroDimensionalSpace Unit :=
  propLogic4 _ _ fact2839 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : TotallySeparatedSpace Unit :=
  propLogic42 _ _ _ fact2840 fact2834 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : T25Space Unit :=
  propLogic4 _ _ fact2841 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : TopologyByExample.FunctionallyHausdorffSpace Unit :=
  propLogic3 _ _ fact2841 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : TopologicalSpace.MetrizableSpace Unit :=
  propLogic4 _ _ fact2839 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : RegularSpace Unit :=
  propLogic4 _ _ fact2844 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : CompletelyRegularSpace Unit :=
  propLogic3 _ _ fact2840 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (Unit)))

private theorem fact2847 : TopologyByExample.FixedPointProperty Unit :=
    TopologyByExample.PolishSpaces.fixedPointProperty_of_unique

private theorem fact2848 : TopologyByExample.EmbeddableInRealLine Unit :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2849 : CompactSpace Unit :=
  propLogic49 _ _ _ fact2847 fact2848 (fun _ _ ↦
    «conditional_rule.fixed-point-property-embeddable-in-real-line-implies-compact» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2850 : NormalSpace Unit :=
  propLogic6 _ _ _ fact2849 fact2836 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (Unit)))

private theorem fact2851 : IndiscreteTopology Unit :=
  propLogic3 _ _ fact2838 (fun _ ↦ «conditional_rule.subsingleton-implies-indiscrete» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : PerfectlyNormalSpace Unit :=
  propLogic4 _ _ fact2851 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : CompletelyNormalSpace Unit :=
  propLogic3 _ _ fact2852 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : PreconnectedSpace Unit :=
  propLogic3 _ _ fact2847 (fun _ ↦ «conditional_rule.fixed-point-property-implies-connected» (X :=
    (Unit)))

private theorem fact2855 : ContractibleSpace Unit :=
    TopologyByExample.PolishSpaces.unit_contractible

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : TopologyByExample.PathPreconnectedSpace Unit :=
  propLogic4 _ _ fact2855 (fun _ ↦ «conditional_rule.contractible-implies-path-connected» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2857 : TopologyByExample.ArcConnectedSpace Unit :=
  propLogic3 _ _ fact2838 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : LocallyConnectedSpace Unit :=
  propLogic4 _ _ fact2835 (fun _ ↦ «conditional_rule.cw-complex-implies-locally-connected» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2859 : LocallyPathConnectedSpace Unit :=
  propLogic4 _ _ fact2835 (fun _ ↦ «conditional_rule.cw-complex-implies-locally-path-connected» (X
    := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : TopologyByExample.LocallyArcConnectedSpace Unit :=
  propLogic4 _ _ fact2839 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : TopologyByExample.BiconnectedSpace Unit :=
  propLogic3 _ _ fact2838 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (Unit)))

private theorem condition2862 : Nonempty Unit := by
  have h6235 : Nonempty Unit := inferInstance
  exact h6235

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : TopologyByExample.HasDispersionPoint Unit :=
  have _h6236 : Nonempty Unit := condition2862
  propLogic3 _ _ fact2838 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : TopologyByExample.StronglyConnectedSpace Unit :=
  propLogic41 _ _ _ fact2861 fact2856 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : TopologyByExample.TotallyPathDisconnectedSpace Unit :=
  propLogic41 _ _ _ fact2861 fact2836 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X := (Unit)))

private theorem fact2866 : TopologyByExample.PunctiformSpace Unit :=
  propLogic251 _ _ _ fact2848 fact2833 (fun _ h2 ↦
    «conditional_rule.embeddable-in-real-line-not-punctiform-implies-not-rigid» (X := (Unit)) (h2
    := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : TotallyDisconnectedSpace Unit :=
  propLogic41 _ _ _ fact2849 fact2866 (fun _ _ ↦
    «conditional_rule.compact-punctiform-implies-totally-disconnected» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : TopologyByExample.ScatteredSpace Unit :=
  propLogic4 _ _ fact2839 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : TopologicalSpace.IsCompletelyMetrizableSpace Unit :=
  propLogic3 _ _ fact2839 (fun _ ↦ «conditional_rule.discrete-implies-completely-metrizable» (X :=
    (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : TopologyByExample.CountablyMetacompactSpace Unit :=
  propLogic104 _ _ _ _ _ fact2834 fact2850 fact2863 fact2858 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact»
    (X := (Unit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ParacompactSpace Unit :=
  propLogic4 _ _ fact2849 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (Unit)))
-- 110000000010000000000000000000: product(opc-rationals, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness21 : (T0Space ((OnePoint ℚ) × (TopologyByExample.RadialPlane))) ∧ (T1Space
    ((OnePoint ℚ) × (TopologyByExample.RadialPlane))) ∧ (¬(T2Space ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    ℚ) × (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    ℚ) × (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint ℚ)
    × (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint ℚ) × (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint ℚ)
    × (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    ℚ) × (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((OnePoint ℚ) × (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.RadialPlane)))) := ⟨fact0, fact1, fact4, fact5, fact6, fact7, fact8, fact9,
    fact10, fact11, fact12, fact13, fact14, fact15, fact16, fact17, fact18, fact19, fact20, fact21,
    fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29, fact30, fact31⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises21 : Core.studyRow ((OnePoint ℚ) × (TopologyByExample.RadialPlane)) = (fun i ↦
    (1027 : Nat).testBit i.val) :=
  Core.mk_realises 1027 (dec_true fact0) (dec_true fact1) (dec_false fact4) (dec_false fact5)
    (dec_false fact6) (dec_false fact7) (dec_false fact8) (dec_false fact9) (dec_false fact10)
    (dec_false fact11) (dec_true fact12) (dec_false fact13) (dec_false fact14) (dec_false fact15)
    (dec_false fact16) (dec_false fact17) (dec_false fact18) (dec_false fact19) (dec_false fact20)
    (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24) (dec_false fact25)
    (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29) (dec_false fact30)
    (dec_false fact31)

/-- Existence of the indicated topological profile. -/
theorem existsRow21 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1027 :
    Nat).testBit i.val) :=
  ⟨((OnePoint ℚ) × (TopologyByExample.RadialPlane)), inferInstance, realises21⟩
-- 000000000010000000100000000000: product(nested-interval, opc-rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness213 : (¬(T0Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ))))
    ∧ (¬(T1Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(T2Space
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(T25Space
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (OnePoint ℚ)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(NormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(CompletelyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (PreconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(LocallyConnectedSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) × (OnePoint ℚ)))) ∧ (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) × (OnePoint ℚ)))) ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (OnePoint ℚ)))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(DiscreteTopology ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (OnePoint ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (OnePoint ℚ)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(ParacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ))))
    := ⟨fact35, fact36, fact37, fact38, fact39, fact40, fact41, fact42, fact43, fact44, fact45,
    fact46, fact47, fact48, fact49, fact50, fact51, fact52, fact53, fact54, fact55, fact56, fact57,
    fact58, fact59, fact60, fact61, fact62, fact63, fact64⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises213 : Core.studyRow ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint
    ℚ)) = (fun i ↦ (263168 : Nat).testBit i.val) :=
  Core.mk_realises 263168 (dec_false fact35) (dec_false fact36) (dec_false fact37) (dec_false
    fact38) (dec_false fact39) (dec_false fact40) (dec_false fact41) (dec_false fact42) (dec_false
    fact43) (dec_false fact44) (dec_true fact45) (dec_false fact46) (dec_false fact47) (dec_false
    fact48) (dec_false fact49) (dec_false fact50) (dec_false fact51) (dec_false fact52) (dec_true
    fact53) (dec_false fact54) (dec_false fact55) (dec_false fact56) (dec_false fact57) (dec_false
    fact58) (dec_false fact59) (dec_false fact60) (dec_false fact61) (dec_false fact62) (dec_false
    fact63) (dec_false fact64)

/-- Existence of the indicated topological profile. -/
theorem existsRow213 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263168
    : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (OnePoint ℚ)), inferInstance, realises213⟩
-- 100000000010000000100000000000: product(opc-rationals, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness214 : (T0Space ((OnePoint ℚ) × (Topology.WithUpper ℝ))) ∧ (¬(T1Space ((OnePoint ℚ)
    × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(T25Space ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(RegularSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace
    ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(NormalSpace ((OnePoint ℚ) × (Topology.WithUpper
    ℝ)))) ∧ (¬(CompletelyNormalSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (PreconnectedSpace
    ((OnePoint ℚ) × (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(LocallyConnectedSpace ((OnePoint ℚ) × (Topology.WithUpper
    ℝ)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint ℚ) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧
    (¬(CompactSpace ((OnePoint ℚ) × (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace ((OnePoint ℚ) ×
    (Topology.WithUpper ℝ)))) := ⟨fact65, fact67, fact68, fact69, fact70, fact71, fact72, fact73,
    fact74, fact75, fact76, fact77, fact78, fact79, fact80, fact81, fact82, fact83, fact84, fact85,
    fact86, fact87, fact88, fact89, fact90, fact91, fact92, fact93, fact94, fact95⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises214 : Core.studyRow ((OnePoint ℚ) × (Topology.WithUpper ℝ)) = (fun i ↦ (263169 :
    Nat).testBit i.val) :=
  Core.mk_realises 263169 (dec_true fact65) (dec_false fact67) (dec_false fact68) (dec_false
    fact69) (dec_false fact70) (dec_false fact71) (dec_false fact72) (dec_false fact73) (dec_false
    fact74) (dec_false fact75) (dec_true fact76) (dec_false fact77) (dec_false fact78) (dec_false
    fact79) (dec_false fact80) (dec_false fact81) (dec_false fact82) (dec_false fact83) (dec_true
    fact84) (dec_false fact85) (dec_false fact86) (dec_false fact87) (dec_false fact88) (dec_false
    fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92) (dec_false fact93) (dec_false
    fact94) (dec_false fact95)

/-- Existence of the indicated topological profile. -/
theorem existsRow214 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263169
    : Nat).testBit i.val) :=
  ⟨((OnePoint ℚ) × (Topology.WithUpper ℝ)), inferInstance, realises214⟩
-- 000000011011000000100000000000: open-nat-cantor-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness226 : (¬(T0Space TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(RegularSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OpenNatCantorIndiscrete) ∧ (CompletelyNormalSpace
    TopologyByExample.OpenNatCantorIndiscrete) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(CompactSpace
    TopologyByExample.OpenNatCantorIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OpenNatCantorIndiscrete)) := ⟨fact96, fact97, fact98, fact99, fact104,
    fact109, fact110, fact112, fact111, fact115, fact117, fact116, fact118, fact105, fact106,
    fact119, fact102, fact120, fact101, fact121, fact122, fact123, fact124, fact125, fact126,
    fact127, fact128, fact113, fact130, fact131⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises226 : Core.studyRow (TopologyByExample.OpenNatCantorIndiscrete) = (fun i ↦ (265600
    : Nat).testBit i.val) :=
  Core.mk_realises 265600 (dec_false fact96) (dec_false fact97) (dec_false fact98) (dec_false
    fact99) (dec_false fact104) (dec_false fact109) (dec_false fact110) (dec_true fact112)
    (dec_true fact111) (dec_false fact115) (dec_true fact117) (dec_true fact116) (dec_false
    fact118) (dec_false fact105) (dec_false fact106) (dec_false fact119) (dec_false fact102)
    (dec_false fact120) (dec_true fact101) (dec_false fact121) (dec_false fact122) (dec_false
    fact123) (dec_false fact124) (dec_false fact125) (dec_false fact126) (dec_false fact127)
    (dec_false fact128) (dec_false fact113) (dec_false fact130) (dec_false fact131)

/-- Existence of the indicated topological profile. -/
theorem existsRow226 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265600
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatCantorIndiscrete), inferInstance, realises226⟩
-- 000000010011100000100000000000: product(omega-one-tail-novak-indiscrete, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness235 : (¬(T0Space ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper
    ℝ)))) ∧ (PreconnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete)
    × (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete)
    × (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)))) := ⟨fact134,
    fact136, fact138, fact140, fact146, fact148, fact150, fact152, fact154, fact156, fact159,
    fact160, fact161, fact163, fact165, fact166, fact167, fact168, fact169, fact171, fact173,
    fact175, fact177, fact179, fact181, fact183, fact185, fact186, fact188, fact191⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises235 : Core.studyRow ((TopologyByExample.OmegaOneTailNovakIndiscrete) ×
    (Topology.WithUpper ℝ)) = (fun i ↦ (269440 : Nat).testBit i.val) :=
  Core.mk_realises 269440 (dec_false fact134) (dec_false fact136) (dec_false fact138) (dec_false
    fact140) (dec_false fact146) (dec_false fact148) (dec_false fact150) (dec_true fact152)
    (dec_false fact154) (dec_false fact156) (dec_true fact159) (dec_true fact160) (dec_true
    fact161) (dec_false fact163) (dec_false fact165) (dec_false fact166) (dec_false fact167)
    (dec_false fact168) (dec_true fact169) (dec_false fact171) (dec_false fact173) (dec_false
    fact175) (dec_false fact177) (dec_false fact179) (dec_false fact181) (dec_false fact183)
    (dec_false fact185) (dec_false fact186) (dec_false fact188) (dec_false fact191)

/-- Existence of the indicated topological profile. -/
theorem existsRow235 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269440
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailNovakIndiscrete) × (Topology.WithUpper ℝ)), inferInstance,
    realises235⟩
-- 000000011011010000100000000000: open-nat-bernstein-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness252 : (¬(T0Space TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OpenNatBernsteinIndiscrete))
    ∧ (¬(RegularSpace TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧ (CompletelyNormalSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (LocallyConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OpenNatBernsteinIndiscrete))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.OpenNatBernsteinIndiscrete))
    ∧ (¬(CompactSpace TopologyByExample.OpenNatBernsteinIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OpenNatBernsteinIndiscrete)) := ⟨fact192, fact193, fact194, fact195, fact200,
    fact204, fact205, fact207, fact206, fact210, fact212, fact211, fact213, fact214, fact201,
    fact215, fact198, fact216, fact197, fact217, fact218, fact219, fact220, fact221, fact222,
    fact223, fact224, fact208, fact226, fact227⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises252 : Core.studyRow (TopologyByExample.OpenNatBernsteinIndiscrete) = (fun i ↦
    (273792 : Nat).testBit i.val) :=
  Core.mk_realises 273792 (dec_false fact192) (dec_false fact193) (dec_false fact194) (dec_false
    fact195) (dec_false fact200) (dec_false fact204) (dec_false fact205) (dec_true fact207)
    (dec_true fact206) (dec_false fact210) (dec_true fact212) (dec_true fact211) (dec_false
    fact213) (dec_true fact214) (dec_false fact201) (dec_false fact215) (dec_false fact198)
    (dec_false fact216) (dec_true fact197) (dec_false fact217) (dec_false fact218) (dec_false
    fact219) (dec_false fact220) (dec_false fact221) (dec_false fact222) (dec_false fact223)
    (dec_false fact224) (dec_false fact208) (dec_false fact226) (dec_false fact227)

/-- Existence of the indicated topological profile. -/
theorem existsRow252 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273792
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatBernsteinIndiscrete), inferInstance, realises252⟩
-- 000000010011011000100000000000: closed-extension(open-nat-cantor-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness269 : (¬(T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)))) := ⟨fact228,
    fact230, fact231, fact232, fact233, fact234, fact235, fact237, fact241, fact242, fact244,
    fact243, fact245, fact247, fact246, fact248, fact249, fact250, fact251, fact252, fact253,
    fact254, fact255, fact256, fact257, fact258, fact259, fact261, fact262, fact264⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises269 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenNatCantorIndiscrete)) = (fun i ↦ (289920 : Nat).testBit i.val) :=
  Core.mk_realises 289920 (dec_false fact228) (dec_false fact230) (dec_false fact231) (dec_false
    fact232) (dec_false fact233) (dec_false fact234) (dec_false fact235) (dec_true fact237)
    (dec_false fact241) (dec_false fact242) (dec_true fact244) (dec_true fact243) (dec_false
    fact245) (dec_true fact247) (dec_true fact246) (dec_false fact248) (dec_false fact249)
    (dec_false fact250) (dec_true fact251) (dec_false fact252) (dec_false fact253) (dec_false
    fact254) (dec_false fact255) (dec_false fact256) (dec_false fact257) (dec_false fact258)
    (dec_false fact259) (dec_false fact261) (dec_false fact262) (dec_false fact264)

/-- Existence of the indicated topological profile. -/
theorem existsRow269 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289920
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OpenNatCantorIndiscrete)), inferInstance,
    realises269⟩
-- 000000010011111000100000000000: open-nat-indiscrete-loop-cube

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness277 : (¬(T0Space TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(T1Space
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(T2Space
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(T25Space
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(RegularSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (NormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (PreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (LocallyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCube) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(DiscreteTopology TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧
    (¬(CompactSpace TopologyByExample.OpenNatIndiscreteLoopCube)) ∧ (¬(ParacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCube)) := ⟨fact265, fact266, fact269, fact270, fact271,
    fact276, fact278, fact279, fact280, fact281, fact283, fact282, fact273, fact284, fact267,
    fact268, fact285, fact286, fact277, fact287, fact288, fact289, fact290, fact291, fact292,
    fact293, fact294, fact295, fact298, fact299⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises277 : Core.studyRow (TopologyByExample.OpenNatIndiscreteLoopCube) = (fun i ↦
    (294016 : Nat).testBit i.val) :=
  Core.mk_realises 294016 (dec_false fact265) (dec_false fact266) (dec_false fact269) (dec_false
    fact270) (dec_false fact271) (dec_false fact276) (dec_false fact278) (dec_true fact279)
    (dec_false fact280) (dec_false fact281) (dec_true fact283) (dec_true fact282) (dec_true
    fact273) (dec_true fact284) (dec_true fact267) (dec_false fact268) (dec_false fact285)
    (dec_false fact286) (dec_true fact277) (dec_false fact287) (dec_false fact288) (dec_false
    fact289) (dec_false fact290) (dec_false fact291) (dec_false fact292) (dec_false fact293)
    (dec_false fact294) (dec_false fact295) (dec_false fact298) (dec_false fact299)

/-- Existence of the indicated topological profile. -/
theorem existsRow277 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (294016
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatIndiscreteLoopCube), inferInstance, realises277⟩
-- 100000010011111000100000000000: open-nat-hewitt-star

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness278 : (T0Space TopologyByExample.OpenNatHewittStar) ∧ (¬(T1Space
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(T2Space TopologyByExample.OpenNatHewittStar)) ∧
    (¬(T25Space TopologyByExample.OpenNatHewittStar)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OpenNatHewittStar)) ∧
    (¬(RegularSpace TopologyByExample.OpenNatHewittStar)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (NormalSpace TopologyByExample.OpenNatHewittStar) ∧
    (¬(CompletelyNormalSpace TopologyByExample.OpenNatHewittStar)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (PreconnectedSpace TopologyByExample.OpenNatHewittStar)
    ∧ (TopologyByExample.PathPreconnectedSpace TopologyByExample.OpenNatHewittStar) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.OpenNatHewittStar) ∧
    (LocallyConnectedSpace TopologyByExample.OpenNatHewittStar) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpenNatHewittStar) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatHewittStar)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatHewittStar) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatHewittStar)) ∧ (¬(CompactSpace TopologyByExample.OpenNatHewittStar)) ∧
    (¬(ParacompactSpace TopologyByExample.OpenNatHewittStar)) := ⟨fact300, fact306, fact309,
    fact310, fact311, fact312, fact316, fact317, fact318, fact319, fact321, fact320, fact314,
    fact322, fact307, fact308, fact324, fact323, fact313, fact326, fact327, fact328, fact329,
    fact331, fact325, fact332, fact333, fact303, fact334, fact335⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises278 : Core.studyRow (TopologyByExample.OpenNatHewittStar) = (fun i ↦ (294017 :
    Nat).testBit i.val) :=
  Core.mk_realises 294017 (dec_true fact300) (dec_false fact306) (dec_false fact309) (dec_false
    fact310) (dec_false fact311) (dec_false fact312) (dec_false fact316) (dec_true fact317)
    (dec_false fact318) (dec_false fact319) (dec_true fact321) (dec_true fact320) (dec_true
    fact314) (dec_true fact322) (dec_true fact307) (dec_false fact308) (dec_false fact324)
    (dec_false fact323) (dec_true fact313) (dec_false fact326) (dec_false fact327) (dec_false
    fact328) (dec_false fact329) (dec_false fact331) (dec_false fact325) (dec_false fact332)
    (dec_false fact333) (dec_false fact303) (dec_false fact334) (dec_false fact335)

/-- Existence of the indicated topological profile. -/
theorem existsRow278 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (294017
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatHewittStar), inferInstance, realises278⟩
-- 000000011011111000100000000000: open-nat-indiscrete-loop-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness279 : (¬(T0Space TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(T1Space
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(T2Space
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(T25Space
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OpenNatIndiscreteLoopCircle))
    ∧ (¬(RegularSpace TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (NormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (CompletelyNormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OpenNatIndiscreteLoopCircle))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(CompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.OpenNatIndiscreteLoopCircle)) := ⟨fact336, fact337, fact340, fact341,
    fact342, fact347, fact349, fact351, fact350, fact354, fact356, fact355, fact344, fact357,
    fact338, fact339, fact360, fact361, fact348, fact362, fact363, fact364, fact365, fact366,
    fact358, fact367, fact368, fact352, fact370, fact371⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises279 : Core.studyRow (TopologyByExample.OpenNatIndiscreteLoopCircle) = (fun i ↦
    (294272 : Nat).testBit i.val) :=
  Core.mk_realises 294272 (dec_false fact336) (dec_false fact337) (dec_false fact340) (dec_false
    fact341) (dec_false fact342) (dec_false fact347) (dec_false fact349) (dec_true fact351)
    (dec_true fact350) (dec_false fact354) (dec_true fact356) (dec_true fact355) (dec_true fact344)
    (dec_true fact357) (dec_true fact338) (dec_false fact339) (dec_false fact360) (dec_false
    fact361) (dec_true fact348) (dec_false fact362) (dec_false fact363) (dec_false fact364)
    (dec_false fact365) (dec_false fact366) (dec_false fact358) (dec_false fact367) (dec_false
    fact368) (dec_false fact352) (dec_false fact370) (dec_false fact371)

/-- Existence of the indicated topological profile. -/
theorem existsRow279 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (294272
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatIndiscreteLoopCircle), inferInstance, realises279⟩
-- 100000011011111000100000000000: open-nat-sierpinski-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness280 : (T0Space TopologyByExample.OpenNatSierpinskiCircle) ∧ (¬(T1Space
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(T2Space
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(T25Space
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(RegularSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (NormalSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (CompletelyNormalSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(CompactSpace
    TopologyByExample.OpenNatSierpinskiCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.OpenNatSierpinskiCircle)) := ⟨fact372, fact378, fact381, fact382, fact383,
    fact384, fact388, fact390, fact389, fact391, fact393, fact392, fact386, fact394, fact379,
    fact380, fact397, fact398, fact385, fact399, fact400, fact401, fact402, fact403, fact395,
    fact404, fact405, fact375, fact406, fact407⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises280 : Core.studyRow (TopologyByExample.OpenNatSierpinskiCircle) = (fun i ↦ (294273
    : Nat).testBit i.val) :=
  Core.mk_realises 294273 (dec_true fact372) (dec_false fact378) (dec_false fact381) (dec_false
    fact382) (dec_false fact383) (dec_false fact384) (dec_false fact388) (dec_true fact390)
    (dec_true fact389) (dec_false fact391) (dec_true fact393) (dec_true fact392) (dec_true fact386)
    (dec_true fact394) (dec_true fact379) (dec_false fact380) (dec_false fact397) (dec_false
    fact398) (dec_true fact385) (dec_false fact399) (dec_false fact400) (dec_false fact401)
    (dec_false fact402) (dec_false fact403) (dec_false fact395) (dec_false fact404) (dec_false
    fact405) (dec_false fact375) (dec_false fact406) (dec_false fact407)

/-- Existence of the indicated topological profile. -/
theorem existsRow280 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (294273
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenNatSierpinskiCircle), inferInstance, realises280⟩
-- 000000010000000000000000000100: sum( omega-one-tail-novak-indiscrete,
--   omega-one-tail-novak-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness436 : (¬(T0Space ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete)
    ⊕ (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) := ⟨fact408, fact409, fact410, fact411,
    fact412, fact413, fact414, fact416, fact417, fact418, fact419, fact420, fact421, fact422,
    fact423, fact426, fact427, fact428, fact429, fact430, fact431, fact432, fact433, fact434,
    fact435, fact436, fact437, fact440, fact441, fact442⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises436 : Core.studyRow ((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) = (fun i ↦ (134217856 : Nat).testBit i.val) :=
  Core.mk_realises 134217856 (dec_false fact408) (dec_false fact409) (dec_false fact410) (dec_false
    fact411) (dec_false fact412) (dec_false fact413) (dec_false fact414) (dec_true fact416)
    (dec_false fact417) (dec_false fact418) (dec_false fact419) (dec_false fact420) (dec_false
    fact421) (dec_false fact422) (dec_false fact423) (dec_false fact426) (dec_false fact427)
    (dec_false fact428) (dec_false fact429) (dec_false fact430) (dec_false fact431) (dec_false
    fact432) (dec_false fact433) (dec_false fact434) (dec_false fact435) (dec_false fact436)
    (dec_false fact437) (dec_true fact440) (dec_false fact441) (dec_false fact442)

/-- Existence of the indicated topological profile. -/
theorem existsRow436 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217856 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailNovakIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailNovakIndiscrete)), inferInstance, realises436⟩
-- 100000010000000000000000000100: sum(omega-one-tail-novak, omega-one-tail-novak)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness437 : (T0Space ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (NormalSpace ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)))) := ⟨fact444,
    fact450, fact454, fact456, fact461, fact465, fact467, fact469, fact471, fact473, fact474,
    fact475, fact476, fact478, fact480, fact482, fact483, fact484, fact485, fact487, fact489,
    fact491, fact493, fact495, fact497, fact499, fact501, fact505, fact506, fact508⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises437 : Core.studyRow ((TopologyByExample.OmegaOneTailNovak) ⊕
    (TopologyByExample.OmegaOneTailNovak)) = (fun i ↦ (134217857 : Nat).testBit i.val) :=
  Core.mk_realises 134217857 (dec_true fact444) (dec_false fact450) (dec_false fact454) (dec_false
    fact456) (dec_false fact461) (dec_false fact465) (dec_false fact467) (dec_true fact469)
    (dec_false fact471) (dec_false fact473) (dec_false fact474) (dec_false fact475) (dec_false
    fact476) (dec_false fact478) (dec_false fact480) (dec_false fact482) (dec_false fact483)
    (dec_false fact484) (dec_false fact485) (dec_false fact487) (dec_false fact489) (dec_false
    fact491) (dec_false fact493) (dec_false fact495) (dec_false fact497) (dec_false fact499)
    (dec_false fact501) (dec_true fact505) (dec_false fact506) (dec_false fact508)

/-- Existence of the indicated topological profile. -/
theorem existsRow437 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217857 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailNovak) ⊕ (TopologyByExample.OmegaOneTailNovak)), inferInstance,
    realises437⟩
-- 000000011000000000000000000100: sum( omega-one-tail-rationals-indiscrete,
--   omega-one-tail-rationals-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness440 : (¬(T0Space ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailRationalsIndiscrete)
    ⊕ (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) := ⟨fact510, fact512, fact514, fact516,
    fact522, fact524, fact526, fact529, fact530, fact533, fact535, fact536, fact537, fact539,
    fact541, fact544, fact545, fact546, fact547, fact549, fact551, fact553, fact555, fact557,
    fact559, fact561, fact563, fact567, fact569, fact571⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises440 : Core.studyRow ((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)) = (fun i ↦ (134218112 : Nat).testBit
    i.val) :=
  Core.mk_realises 134218112 (dec_false fact510) (dec_false fact512) (dec_false fact514) (dec_false
    fact516) (dec_false fact522) (dec_false fact524) (dec_false fact526) (dec_true fact529)
    (dec_true fact530) (dec_false fact533) (dec_false fact535) (dec_false fact536) (dec_false
    fact537) (dec_false fact539) (dec_false fact541) (dec_false fact544) (dec_false fact545)
    (dec_false fact546) (dec_false fact547) (dec_false fact549) (dec_false fact551) (dec_false
    fact553) (dec_false fact555) (dec_false fact557) (dec_false fact559) (dec_false fact561)
    (dec_false fact563) (dec_true fact567) (dec_false fact569) (dec_false fact571)

/-- Existence of the indicated topological profile. -/
theorem existsRow440 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218112 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailRationalsIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)), inferInstance, realises440⟩
-- 000000010011100000000000000100: uniform-cone(omega-one-tail-novak-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness490 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) := ⟨fact572, fact573, fact574, fact575,
    fact576, fact577, fact578, fact579, fact580, fact581, fact583, fact582, fact584, fact585,
    fact586, fact587, fact588, fact589, fact590, fact591, fact592, fact593, fact594, fact595,
    fact597, fact596, fact598, fact599, fact600, fact601⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises490 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) = (fun i ↦ (134225024 : Nat).testBit i.val) :=
  Core.mk_realises 134225024 (dec_false fact572) (dec_false fact573) (dec_false fact574) (dec_false
    fact575) (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_true fact579)
    (dec_false fact580) (dec_false fact581) (dec_true fact583) (dec_true fact582) (dec_true
    fact584) (dec_false fact585) (dec_false fact586) (dec_false fact587) (dec_false fact588)
    (dec_false fact589) (dec_false fact590) (dec_false fact591) (dec_false fact592) (dec_false
    fact593) (dec_false fact594) (dec_false fact595) (dec_false fact597) (dec_false fact596)
    (dec_false fact598) (dec_true fact599) (dec_false fact600) (dec_false fact601)

/-- Existence of the indicated topological profile. -/
theorem existsRow490 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225024 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovakIndiscrete)), inferInstance,
    realises490⟩
-- 100000010011100000000000000100: uniform-cone(omega-one-tail-novak)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness491 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)))) := ⟨fact602, fact603,
    fact604, fact605, fact606, fact607, fact608, fact609, fact610, fact611, fact613, fact612,
    fact614, fact615, fact616, fact617, fact618, fact619, fact620, fact621, fact622, fact623,
    fact624, fact625, fact627, fact626, fact628, fact629, fact630, fact631⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises491 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailNovak)) = (fun i ↦ (134225025 : Nat).testBit i.val) :=
  Core.mk_realises 134225025 (dec_true fact602) (dec_false fact603) (dec_false fact604) (dec_false
    fact605) (dec_false fact606) (dec_false fact607) (dec_false fact608) (dec_true fact609)
    (dec_false fact610) (dec_false fact611) (dec_true fact613) (dec_true fact612) (dec_true
    fact614) (dec_false fact615) (dec_false fact616) (dec_false fact617) (dec_false fact618)
    (dec_false fact619) (dec_false fact620) (dec_false fact621) (dec_false fact622) (dec_false
    fact623) (dec_false fact624) (dec_false fact625) (dec_false fact627) (dec_false fact626)
    (dec_false fact628) (dec_true fact629) (dec_false fact630) (dec_false fact631)

/-- Existence of the indicated topological profile. -/
theorem existsRow491 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225025 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailNovak)), inferInstance,
    realises491⟩
-- 000000010000010000000000000100: sum( omega-one-tail-kirch-indiscrete,
--   omega-one-tail-kirch-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness511 : (¬(T0Space ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete)
    ⊕ (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) := ⟨fact632, fact633, fact635, fact637,
    fact641, fact642, fact643, fact644, fact645, fact646, fact648, fact649, fact650, fact651,
    fact652, fact654, fact655, fact656, fact657, fact659, fact660, fact662, fact664, fact665,
    fact668, fact669, fact671, fact672, fact673, fact674⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises511 : Core.studyRow ((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) = (fun i ↦ (134226048 : Nat).testBit i.val) :=
  Core.mk_realises 134226048 (dec_false fact632) (dec_false fact633) (dec_false fact635) (dec_false
    fact637) (dec_false fact641) (dec_false fact642) (dec_false fact643) (dec_true fact644)
    (dec_false fact645) (dec_false fact646) (dec_false fact648) (dec_false fact649) (dec_false
    fact650) (dec_true fact651) (dec_false fact652) (dec_false fact654) (dec_false fact655)
    (dec_false fact656) (dec_false fact657) (dec_false fact659) (dec_false fact660) (dec_false
    fact662) (dec_false fact664) (dec_false fact665) (dec_false fact668) (dec_false fact669)
    (dec_false fact671) (dec_true fact672) (dec_false fact673) (dec_false fact674)

/-- Existence of the indicated topological profile. -/
theorem existsRow511 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226048 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKirchIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailKirchIndiscrete)), inferInstance, realises511⟩
-- 000000010010010000000000000100: wedge( closed-long-ray, uniform-cone(
--   omega-one-tail-kirch-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness532 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) := ⟨fact676,
    fact678, fact680, fact682, fact684, fact685, fact686, fact687, fact688, fact689, fact690,
    fact691, fact692, fact693, fact694, fact695, fact699, fact700, fact701, fact702, fact703,
    fact704, fact705, fact706, fact707, fact708, fact709, fact710, fact711, fact712⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises532 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) = (fun i ↦ (134227072 : Nat).testBit i.val)
    :=
  Core.mk_realises 134227072 (dec_false fact676) (dec_false fact678) (dec_false fact680) (dec_false
    fact682) (dec_false fact684) (dec_false fact685) (dec_false fact686) (dec_true fact687)
    (dec_false fact688) (dec_false fact689) (dec_true fact690) (dec_false fact691) (dec_false
    fact692) (dec_true fact693) (dec_false fact694) (dec_false fact695) (dec_false fact699)
    (dec_false fact700) (dec_false fact701) (dec_false fact702) (dec_false fact703) (dec_false
    fact704) (dec_false fact705) (dec_false fact706) (dec_false fact707) (dec_false fact708)
    (dec_false fact709) (dec_true fact710) (dec_false fact711) (dec_false fact712)

/-- Existence of the indicated topological profile. -/
theorem existsRow532 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227072 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))),
    inferInstance, realises532⟩
-- 000000010011110000000000000100: uniform-cone(omega-one-tail-kirch-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness565 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) := ⟨fact675, fact677, fact679, fact681,
    fact683, Shared01.fact1078, Shared01.fact1068, Shared01.fact1075, Shared01.fact1067,
    Shared01.fact1077, Shared01.fact1070, Shared01.fact1069, fact713, Shared01.fact1073,
    Shared01.fact1074, fact714, fact696, fact697, fact715, fact716, fact717, fact718, fact719,
    fact720, fact722, fact721, fact723, Shared01.fact1071, Shared01.fact1066, Shared01.fact1076⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises565 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) = (fun i ↦ (134233216 : Nat).testBit i.val) :=
  Core.mk_realises 134233216 (dec_false fact675) (dec_false fact677) (dec_false fact679) (dec_false
    fact681) (dec_false fact683) (dec_false Shared01.fact1078) (dec_false Shared01.fact1068)
    (dec_true Shared01.fact1075) (dec_false Shared01.fact1067) (dec_false Shared01.fact1077)
    (dec_true Shared01.fact1070) (dec_true Shared01.fact1069) (dec_true fact713) (dec_true
    Shared01.fact1073) (dec_false Shared01.fact1074) (dec_false fact714) (dec_false fact696)
    (dec_false fact697) (dec_false fact715) (dec_false fact716) (dec_false fact717) (dec_false
    fact718) (dec_false fact719) (dec_false fact720) (dec_false fact722) (dec_false fact721)
    (dec_false fact723) (dec_true Shared01.fact1071) (dec_false Shared01.fact1066) (dec_false
    Shared01.fact1076)

/-- Existence of the indicated topological profile. -/
theorem existsRow565 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233216 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)), inferInstance,
    realises565⟩
-- 100000010000011000000000000100: sum( omega-one-tail-open-nat-hewitt-star,
--   omega-one-tail-open-nat-hewitt-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness581 : (T0Space ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailOpenNatHewittStar)
    ⊕ (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailOpenNatHewittStar)
    ⊕ (TopologyByExample.OmegaOneTailOpenNatHewittStar))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)))) := ⟨fact725, fact731, fact735, fact737,
    fact742, fact744, fact747, fact749, fact751, fact753, fact754, fact755, fact756, fact758,
    fact759, fact760, fact761, fact762, fact763, fact766, fact768, fact770, fact772, fact775,
    fact776, fact778, fact780, fact784, fact785, fact787⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises581 : Core.studyRow ((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)) = (fun i ↦ (134242433 : Nat).testBit i.val)
    :=
  Core.mk_realises 134242433 (dec_true fact725) (dec_false fact731) (dec_false fact735) (dec_false
    fact737) (dec_false fact742) (dec_false fact744) (dec_false fact747) (dec_true fact749)
    (dec_false fact751) (dec_false fact753) (dec_false fact754) (dec_false fact755) (dec_false
    fact756) (dec_true fact758) (dec_true fact759) (dec_false fact760) (dec_false fact761)
    (dec_false fact762) (dec_false fact763) (dec_false fact766) (dec_false fact768) (dec_false
    fact770) (dec_false fact772) (dec_false fact775) (dec_false fact776) (dec_false fact778)
    (dec_false fact780) (dec_true fact784) (dec_false fact785) (dec_false fact787)

/-- Existence of the indicated topological profile. -/
theorem existsRow581 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242433 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailOpenNatHewittStar) ⊕
    (TopologyByExample.OmegaOneTailOpenNatHewittStar)), inferInstance, realises581⟩
-- 000000000010000000100000000100: product(cofinite-naturals, omega-one-tail-novak-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness659 : (¬(T0Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T1Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(RegularSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (PreconnectedSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(LocallyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(LocallyPathConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℕ)
    × (TopologyByExample.OmegaOneTailNovakIndiscrete)))) := ⟨fact789, fact790, fact791, fact792,
    fact793, fact794, fact795, fact796, fact797, fact798, fact799, fact800, fact801, fact802,
    fact803, fact804, fact805, fact806, fact807, fact808, fact809, fact810, fact811, fact812,
    fact813, fact814, fact815, fact816, fact817, fact818⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises659 : Core.studyRow ((CofiniteTopology ℕ) ×
    (TopologyByExample.OmegaOneTailNovakIndiscrete)) = (fun i ↦ (134480896 : Nat).testBit i.val) :=
  Core.mk_realises 134480896 (dec_false fact789) (dec_false fact790) (dec_false fact791) (dec_false
    fact792) (dec_false fact793) (dec_false fact794) (dec_false fact795) (dec_false fact796)
    (dec_false fact797) (dec_false fact798) (dec_true fact799) (dec_false fact800) (dec_false
    fact801) (dec_false fact802) (dec_false fact803) (dec_false fact804) (dec_false fact805)
    (dec_false fact806) (dec_true fact807) (dec_false fact808) (dec_false fact809) (dec_false
    fact810) (dec_false fact811) (dec_false fact812) (dec_false fact813) (dec_false fact814)
    (dec_false fact815) (dec_true fact816) (dec_false fact817) (dec_false fact818)

/-- Existence of the indicated topological profile. -/
theorem existsRow659 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480896 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) × (TopologyByExample.OmegaOneTailNovakIndiscrete)), inferInstance,
    realises659⟩
-- 110000000010000000100000000100: wedge(kirch-space, opc-hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness661 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)))) := ⟨fact820, fact822, fact824, fact825, fact826,
    fact827, fact828, fact829, fact830, fact831, fact832, fact833, fact834, fact835, fact836,
    fact837, fact839, fact840, fact841, fact843, fact844, fact845, fact846, fact847, fact848,
    fact849, fact850, fact851, fact852, fact853⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises661 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpcHewittCondensedComb)) = (fun i ↦
    (134480899 : Nat).testBit i.val) :=
  Core.mk_realises 134480899 (dec_true fact820) (dec_true fact822) (dec_false fact824) (dec_false
    fact825) (dec_false fact826) (dec_false fact827) (dec_false fact828) (dec_false fact829)
    (dec_false fact830) (dec_false fact831) (dec_true fact832) (dec_false fact833) (dec_false
    fact834) (dec_false fact835) (dec_false fact836) (dec_false fact837) (dec_false fact839)
    (dec_false fact840) (dec_true fact841) (dec_false fact843) (dec_false fact844) (dec_false
    fact845) (dec_false fact846) (dec_false fact847) (dec_false fact848) (dec_false fact849)
    (dec_false fact850) (dec_true fact851) (dec_false fact852) (dec_false fact853)

/-- Existence of the indicated topological profile. -/
theorem existsRow661 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480899 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpcHewittCondensedComb)), inferInstance, realises661⟩
-- 000000010011000000100000000100: omega-one-tail-novak-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness670 : (¬(T0Space TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailNovakIndiscrete))
    ∧ (¬(RegularSpace TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOneTailNovakIndiscrete))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailNovakIndiscrete) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailNovakIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailNovakIndiscrete)) := ⟨fact132, fact135, fact137, fact139,
    fact145, fact147, fact149, fact415, fact153, fact155, fact158, fact157, fact424, fact162,
    fact164, fact425, fact143, fact854, fact142, fact170, fact172, fact174, fact176, fact178,
    fact180, fact182, fact184, fact439, fact187, fact190⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises670 : Core.studyRow (TopologyByExample.OmegaOneTailNovakIndiscrete) = (fun i ↦
    (134483072 : Nat).testBit i.val) :=
  Core.mk_realises 134483072 (dec_false fact132) (dec_false fact135) (dec_false fact137) (dec_false
    fact139) (dec_false fact145) (dec_false fact147) (dec_false fact149) (dec_true fact415)
    (dec_false fact153) (dec_false fact155) (dec_true fact158) (dec_true fact157) (dec_false
    fact424) (dec_false fact162) (dec_false fact164) (dec_false fact425) (dec_false fact143)
    (dec_false fact854) (dec_true fact142) (dec_false fact170) (dec_false fact172) (dec_false
    fact174) (dec_false fact176) (dec_false fact178) (dec_false fact180) (dec_false fact182)
    (dec_false fact184) (dec_true fact439) (dec_false fact187) (dec_false fact190)

/-- Existence of the indicated topological profile. -/
theorem existsRow670 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134483072 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailNovakIndiscrete), inferInstance, realises670⟩
-- 100000010011000000100000000100: omega-one-tail-novak

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness671 : (T0Space TopologyByExample.OmegaOneTailNovak) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailNovak)) ∧
    (¬(T25Space TopologyByExample.OmegaOneTailNovak)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailNovak)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailNovak)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (NormalSpace TopologyByExample.OmegaOneTailNovak) ∧
    (¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailNovak)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (PreconnectedSpace TopologyByExample.OmegaOneTailNovak)
    ∧ (TopologyByExample.PathPreconnectedSpace TopologyByExample.OmegaOneTailNovak) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.OmegaOneTailNovak)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailNovak)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailNovak)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailNovak) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailNovak)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailNovak) ∧ (¬(CompactSpace TopologyByExample.OmegaOneTailNovak)) ∧
    (¬(ParacompactSpace TopologyByExample.OmegaOneTailNovak)) := ⟨fact443, fact449, fact453,
    fact455, fact460, fact464, fact466, fact468, fact470, fact472, fact855, fact451, fact452,
    fact477, fact479, fact481, fact458, fact856, fact457, fact486, fact488, fact490, fact492,
    fact494, fact496, fact498, fact500, fact504, fact446, fact507⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises671 : Core.studyRow (TopologyByExample.OmegaOneTailNovak) = (fun i ↦ (134483073 :
    Nat).testBit i.val) :=
  Core.mk_realises 134483073 (dec_true fact443) (dec_false fact449) (dec_false fact453) (dec_false
    fact455) (dec_false fact460) (dec_false fact464) (dec_false fact466) (dec_true fact468)
    (dec_false fact470) (dec_false fact472) (dec_true fact855) (dec_true fact451) (dec_false
    fact452) (dec_false fact477) (dec_false fact479) (dec_false fact481) (dec_false fact458)
    (dec_false fact856) (dec_true fact457) (dec_false fact486) (dec_false fact488) (dec_false
    fact490) (dec_false fact492) (dec_false fact494) (dec_false fact496) (dec_false fact498)
    (dec_false fact500) (dec_true fact504) (dec_false fact446) (dec_false fact507)

/-- Existence of the indicated topological profile. -/
theorem existsRow671 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134483073 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailNovak), inferInstance, realises671⟩
-- 000000011011000000100000000100: omega-one-tail-rationals-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness672 : (¬(T0Space TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailRationalsIndiscrete)
    ∧ (¬(CompactSpace TopologyByExample.OmegaOneTailRationalsIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailRationalsIndiscrete)) := ⟨fact509, fact511, fact513, fact515,
    fact521, fact523, fact525, fact528, fact527, fact532, fact858, fact857, fact542, fact538,
    fact540, fact543, fact519, fact859, fact518, fact548, fact550, fact552, fact554, fact556,
    fact558, fact560, fact562, fact566, fact568, fact570⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises672 : Core.studyRow (TopologyByExample.OmegaOneTailRationalsIndiscrete) = (fun i ↦
    (134483328 : Nat).testBit i.val) :=
  Core.mk_realises 134483328 (dec_false fact509) (dec_false fact511) (dec_false fact513) (dec_false
    fact515) (dec_false fact521) (dec_false fact523) (dec_false fact525) (dec_true fact528)
    (dec_true fact527) (dec_false fact532) (dec_true fact858) (dec_true fact857) (dec_false
    fact542) (dec_false fact538) (dec_false fact540) (dec_false fact543) (dec_false fact519)
    (dec_false fact859) (dec_true fact518) (dec_false fact548) (dec_false fact550) (dec_false
    fact552) (dec_false fact554) (dec_false fact556) (dec_false fact558) (dec_false fact560)
    (dec_false fact562) (dec_true fact566) (dec_false fact568) (dec_false fact570)

/-- Existence of the indicated topological profile. -/
theorem existsRow672 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134483328 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailRationalsIndiscrete), inferInstance, realises672⟩
-- 100000011011000000100000000100: omega-one-tail-rationals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness673 : (T0Space TopologyByExample.OmegaOneTailRationals) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailRationals)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailRationals) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailRationals)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailRationals)) := ⟨fact860, fact865, fact868, fact869, fact873,
    fact876, fact877, fact879, fact878, fact880, fact881, fact866, fact867, fact882, fact883,
    fact884, fact871, fact885, fact870, fact886, fact887, fact888, fact889, fact890, fact891,
    fact894, fact895, fact897, fact862, fact893⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises673 : Core.studyRow (TopologyByExample.OmegaOneTailRationals) = (fun i ↦
    (134483329 : Nat).testBit i.val) :=
  Core.mk_realises 134483329 (dec_true fact860) (dec_false fact865) (dec_false fact868) (dec_false
    fact869) (dec_false fact873) (dec_false fact876) (dec_false fact877) (dec_true fact879)
    (dec_true fact878) (dec_false fact880) (dec_true fact881) (dec_true fact866) (dec_false
    fact867) (dec_false fact882) (dec_false fact883) (dec_false fact884) (dec_false fact871)
    (dec_false fact885) (dec_true fact870) (dec_false fact886) (dec_false fact887) (dec_false
    fact888) (dec_false fact889) (dec_false fact890) (dec_false fact891) (dec_false fact894)
    (dec_false fact895) (dec_true fact897) (dec_false fact862) (dec_false fact893)

/-- Existence of the indicated topological profile. -/
theorem existsRow673 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134483329 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailRationals), inferInstance, realises673⟩
-- 000000010011100000100000000100: product(omega-one-tail-novak, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness681 : (¬(T0Space ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ)
    ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology
    (ℝ) ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailNovak) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailNovak)
    × (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)))) := ⟨fact899, fact900, fact901,
    fact902, fact903, fact904, fact905, fact906, fact907, fact908, fact909, fact910, fact911,
    fact912, fact913, fact914, fact915, fact916, fact917, fact918, fact919, fact920, fact921,
    fact922, fact923, fact924, fact925, fact926, fact927, fact928⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises681 : Core.studyRow ((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤))
    = (fun i ↦ (134487168 : Nat).testBit i.val) :=
  Core.mk_realises 134487168 (dec_false fact899) (dec_false fact900) (dec_false fact901) (dec_false
    fact902) (dec_false fact903) (dec_false fact904) (dec_false fact905) (dec_true fact906)
    (dec_false fact907) (dec_false fact908) (dec_true fact909) (dec_true fact910) (dec_true
    fact911) (dec_false fact912) (dec_false fact913) (dec_false fact914) (dec_false fact915)
    (dec_false fact916) (dec_true fact917) (dec_false fact918) (dec_false fact919) (dec_false
    fact920) (dec_false fact921) (dec_false fact922) (dec_false fact923) (dec_false fact924)
    (dec_false fact925) (dec_true fact926) (dec_false fact927) (dec_false fact928)

/-- Existence of the indicated topological profile. -/
theorem existsRow681 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487168 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailNovak) × (WithTopology (ℝ) ⊤)), inferInstance, realises681⟩
-- 000000010011010000100000000100: omega-one-tail-kirch-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness696 : (¬(T0Space TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailKirchIndiscrete))
    ∧ (¬(RegularSpace TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOneTailKirchIndiscrete))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailKirchIndiscrete) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailKirchIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailKirchIndiscrete)) := ⟨Shared01.fact622, Shared01.fact624,
    fact634, fact636, fact640, Shared01.fact609, Shared01.fact610, Shared01.fact619,
    Shared01.fact608, Shared01.fact621, Shared01.fact613, Shared01.fact612, fact929,
    Shared01.fact617, Shared01.fact618, fact653, Shared01.fact606, fact930, fact638, fact658,
    Shared01.fact625, fact661, fact663, Shared01.fact623, fact667, fact666, fact670,
    Shared01.fact616, Shared01.fact607, Shared01.fact620⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises696 : Core.studyRow (TopologyByExample.OmegaOneTailKirchIndiscrete) = (fun i ↦
    (134491264 : Nat).testBit i.val) :=
  Core.mk_realises 134491264 (dec_false Shared01.fact622) (dec_false Shared01.fact624) (dec_false
    fact634) (dec_false fact636) (dec_false fact640) (dec_false Shared01.fact609) (dec_false
    Shared01.fact610) (dec_true Shared01.fact619) (dec_false Shared01.fact608) (dec_false
    Shared01.fact621) (dec_true Shared01.fact613) (dec_true Shared01.fact612) (dec_false fact929)
    (dec_true Shared01.fact617) (dec_false Shared01.fact618) (dec_false fact653) (dec_false
    Shared01.fact606) (dec_false fact930) (dec_true fact638) (dec_false fact658) (dec_false
    Shared01.fact625) (dec_false fact661) (dec_false fact663) (dec_false Shared01.fact623)
    (dec_false fact667) (dec_false fact666) (dec_false fact670) (dec_true Shared01.fact616)
    (dec_false Shared01.fact607) (dec_false Shared01.fact620)

/-- Existence of the indicated topological profile. -/
theorem existsRow696 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491264 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailKirchIndiscrete), inferInstance, realises696⟩
-- 000000000011110000100000000100: product(omega-one-tail-kirch-indiscrete, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness700 : (¬(T0Space ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(NormalSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete)
    × (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)))) := ⟨fact932, fact933, fact934, fact935, fact936,
    fact937, fact938, fact939, fact940, fact941, fact942, fact943, fact944, fact945, fact946,
    fact947, fact948, fact949, fact950, fact951, fact952, fact953, fact954, fact955, fact956,
    fact957, fact958, fact959, fact960, fact961⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises700 : Core.studyRow ((TopologyByExample.OmegaOneTailKirchIndiscrete) ×
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (134495232 : Nat).testBit i.val) :=
  Core.mk_realises 134495232 (dec_false fact932) (dec_false fact933) (dec_false fact934) (dec_false
    fact935) (dec_false fact936) (dec_false fact937) (dec_false fact938) (dec_false fact939)
    (dec_false fact940) (dec_false fact941) (dec_true fact942) (dec_true fact943) (dec_true
    fact944) (dec_true fact945) (dec_false fact946) (dec_false fact947) (dec_false fact948)
    (dec_false fact949) (dec_true fact950) (dec_false fact951) (dec_false fact952) (dec_false
    fact953) (dec_false fact954) (dec_false fact955) (dec_false fact956) (dec_false fact957)
    (dec_false fact958) (dec_true fact959) (dec_false fact960) (dec_false fact961)

/-- Existence of the indicated topological profile. -/
theorem existsRow700 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495232 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKirchIndiscrete) × (TopologyByExample.OverlappingInterval)),
    inferInstance, realises700⟩
-- 100000010011110000100000000100: product(omega-one-tail-long-circle, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness708 : (T0Space ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailLongCircle)
    × (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (NormalSpace ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (PreconnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)))) := ⟨fact963,
    fact970, fact972, fact974, fact979, fact983, fact985, fact987, fact988, fact990, fact993,
    fact994, fact997, fact999, fact1001, fact1002, fact1003, fact1004, fact1005, fact1006,
    fact1008, fact1010, fact1012, fact1015, fact1017, fact1021, fact1023, fact1026, fact1027,
    fact1028⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises708 : Core.studyRow ((TopologyByExample.OmegaOneTailLongCircle) ×
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (134495361 : Nat).testBit i.val) :=
  Core.mk_realises 134495361 (dec_true fact963) (dec_false fact970) (dec_false fact972) (dec_false
    fact974) (dec_false fact979) (dec_false fact983) (dec_false fact985) (dec_true fact987)
    (dec_false fact988) (dec_false fact990) (dec_true fact993) (dec_true fact994) (dec_true
    fact997) (dec_true fact999) (dec_false fact1001) (dec_false fact1002) (dec_false fact1003)
    (dec_false fact1004) (dec_true fact1005) (dec_false fact1006) (dec_false fact1008) (dec_false
    fact1010) (dec_false fact1012) (dec_false fact1015) (dec_false fact1017) (dec_false fact1021)
    (dec_false fact1023) (dec_true fact1026) (dec_false fact1027) (dec_false fact1028)

/-- Existence of the indicated topological profile. -/
theorem existsRow708 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495361 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailLongCircle) × (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises708⟩
-- 100000011011110000100000000100: omega-one-tail-long-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness710 : (T0Space TopologyByExample.OmegaOneTailLongCircle) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailLongCircle) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailLongCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailLongCircle)) := ⟨fact962, fact968, fact971, fact973, fact978,
    fact982, fact984, fact1029, fact1013, fact989, fact992, fact991, fact995, fact998, fact1000,
    fact1030, fact976, fact1031, fact975, fact996, fact1007, fact1009, fact1011, fact1014,
    fact1016, fact1020, fact1022, fact1025, fact965, fact1019⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises710 : Core.studyRow (TopologyByExample.OmegaOneTailLongCircle) = (fun i ↦
    (134495617 : Nat).testBit i.val) :=
  Core.mk_realises 134495617 (dec_true fact962) (dec_false fact968) (dec_false fact971) (dec_false
    fact973) (dec_false fact978) (dec_false fact982) (dec_false fact984) (dec_true fact1029)
    (dec_true fact1013) (dec_false fact989) (dec_true fact992) (dec_true fact991) (dec_true
    fact995) (dec_true fact998) (dec_false fact1000) (dec_false fact1030) (dec_false fact976)
    (dec_false fact1031) (dec_true fact975) (dec_false fact996) (dec_false fact1007) (dec_false
    fact1009) (dec_false fact1011) (dec_false fact1014) (dec_false fact1016) (dec_false fact1020)
    (dec_false fact1022) (dec_true fact1025) (dec_false fact965) (dec_false fact1019)

/-- Existence of the indicated topological profile. -/
theorem existsRow710 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495617 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailLongCircle), inferInstance, realises710⟩
-- 100000010011111000100000000100: omega-one-tail-open-nat-hewitt-star

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness724 : (T0Space TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailOpenNatHewittStar) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailOpenNatHewittStar)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailOpenNatHewittStar)) := ⟨fact724, fact730, fact734, fact736,
    fact741, fact743, fact746, fact748, fact750, fact752, fact1033, fact1032, fact773, fact757,
    fact732, fact733, fact739, fact1034, fact738, fact765, fact767, fact769, fact771, fact774,
    fact764, fact777, fact779, fact783, fact727, fact786⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises724 : Core.studyRow (TopologyByExample.OmegaOneTailOpenNatHewittStar) = (fun i ↦
    (134511745 : Nat).testBit i.val) :=
  Core.mk_realises 134511745 (dec_true fact724) (dec_false fact730) (dec_false fact734) (dec_false
    fact736) (dec_false fact741) (dec_false fact743) (dec_false fact746) (dec_true fact748)
    (dec_false fact750) (dec_false fact752) (dec_true fact1033) (dec_true fact1032) (dec_true
    fact773) (dec_true fact757) (dec_true fact732) (dec_false fact733) (dec_false fact739)
    (dec_false fact1034) (dec_true fact738) (dec_false fact765) (dec_false fact767) (dec_false
    fact769) (dec_false fact771) (dec_false fact774) (dec_false fact764) (dec_false fact777)
    (dec_false fact779) (dec_true fact783) (dec_false fact727) (dec_false fact786)

/-- Existence of the indicated topological profile. -/
theorem existsRow724 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511745 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailOpenNatHewittStar), inferInstance, realises724⟩
-- 100000011011111000100000000100: omega-one-tail-sierpinski-circle

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11
