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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : LocallyPathConnectedSpace (sp78) :=
  propLogic33 _ _ Shared02.fact874 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : TopologyByExample.LocallyArcConnectedSpace (sp78) :=
  propLogic33 _ _ Shared02.fact873 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  have _h4813 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact2246 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  have _h4818 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  propLogic1 _ _ fact2231 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TotallyDisconnectedSpace (sp78)) :=
  propLogic1 _ _ fact2231 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic1 _ _ fact2232 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(ZeroDimensionalSpace (sp78)) :=
  have _h4827 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  have _h4830 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic28 _ _ Shared00.fact433 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(DiscreteTopology (sp78)) :=
  propLogic0 _ _ fact2254 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic28 _ _ Shared00.fact434
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic64 _ _ Shared00.fact442 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : CompactSpace (sp78) :=
  have _h4841 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic3 _ _ Shared00.fact428 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ParacompactSpace (sp78) :=
  propLogic26 _ _ Shared00.fact451 («conditional_rule.uniform-cone-paracompact» (X := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(T0Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact158 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(T1Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1818 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(T2Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1820 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(T25Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1822 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact157 fact1824
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(RegularSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1826 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact157 fact1828
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(NormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact746 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact728
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1830
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact730 fact174
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : TopologyByExample.PathPreconnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : TopologyByExample.PathPreconnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact748 fact2271
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (sp75)))

private theorem fact2273 : Countable (sp75) :=
    TopologyByExample.CardinalitySpaceCoverage.openExtensionPair_countable

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(DiscreteTopology (sp75)) :=
  have _h4875 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (WithTopology Bool ⊤)))

private theorem fact2275 : ¬(Subsingleton (sp75)) :=
  propLogic1 _ _ fact2274 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic12 _ _ _ fact2273 fact2275 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact157 fact2276 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact739
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact740
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic63 _ _ _ Shared01.fact426 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact2280
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

private theorem condition2282 : Nontrivial TopologyByExample.OpcHewittCondensedComb := by
  have h4889 : Nontrivial TopologyByExample.OpcHewittCondensedComb :=
    TopologyByExample.OpcHewittCondensedComb.nontrivial
  exact h4889

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  have _h4890 : Nontrivial TopologyByExample.OpcHewittCondensedComb := condition2282
  propLogic69 _ _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact730 fact174 fact2091
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact2283 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : TopologyByExample.StronglyConnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : TopologyByExample.StronglyConnectedSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact729 fact2285
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1834
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TotallyDisconnectedSpace (sp75)) :=
  have _h4902 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact2288
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TotallySeparatedSpace (sp75)) :=
  have _h4907 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact2290
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpcHewittCondensedComb))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(ZeroDimensionalSpace (sp75)) :=
  have _h4912 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact2292
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic23 _ _ Shared03.fact599 («conditional_rule.open-extension-scattered» (X := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact2294 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(DiscreteTopology (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact157 fact2274 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact738 fact157 fact1841 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  have _h4925 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact738 fact157 fact2298
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact733 fact1845
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedComb)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : CompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact719 fact2105
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ParacompactSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact738 fact157 Shared03.fact747 fact1848
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittCondensedComb)) (Y :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(T0Space (sp72)) :=
  have _h4935 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4936 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(T1Space (sp72)) :=
  have _h4939 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4940 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T2Space (sp72)) :=
  have _h4943 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4944 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(T25Space (sp72)) :=
  have _h4947 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4948 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  have _h4951 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4952 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(RegularSpace (sp72)) :=
  have _h4955 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4956 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic93 _ _ _ Shared02.fact526 («conditional_rule.product-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(CompletelyRegularSpace (sp72)) :=
  have _h4959 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4960 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic93 _ _ _ Shared02.fact527 («conditional_rule.product-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : NormalSpace (sp72) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact689 Shared03.fact704 Shared03.fact825
    Shared02.fact544 Shared02.fact532
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(CompletelyNormalSpace (sp72)) :=
  have _h4965 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared02.fact524 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(PerfectlyNormalSpace (sp72)) :=
  have _h4968 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared02.fact546 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : PreconnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared03.fact615 Shared02.fact530 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : TopologyByExample.PathPreconnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared03.fact634 Shared02.fact529 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

private theorem fact2315 : Countable (sp72) :=
  propLogic49 _ _ _ Shared03.fact595 Shared02.fact515 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(DiscreteTopology (sp72)) :=
  have _h4979 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

private theorem fact2317 : ¬(Subsingleton (sp72)) :=
  propLogic1 _ _ fact2316 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic12 _ _ _ fact2315 fact2317 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(LocallyConnectedSpace (sp72)) :=
  have _h4984 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4985 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic93 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(LocallyPathConnectedSpace (sp72)) :=
  have _h4988 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h4989 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic93 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2320 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic194 _ _ _ Shared03.fact597 Shared02.fact517
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact2322 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : TopologyByExample.StronglyConnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared03.fact624 Shared02.fact536 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  have _h5000 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5001 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TotallyDisconnectedSpace (sp72)) :=
  have _h5004 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5005 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TotallySeparatedSpace (sp72)) :=
  have _h5008 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5009 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(ZeroDimensionalSpace (sp72)) :=
  have _h5012 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5013 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic93 _ _ _ Shared02.fact555 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  have _h5016 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5017 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  have _h5020 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5021 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  have _h5024 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5025 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared02.fact533
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : CompactSpace (sp72) :=
  propLogic49 _ _ _ Shared03.fact689 Shared02.fact522 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ParacompactSpace (sp72) :=
  propLogic101 _ _ _ Shared03.fact689 Shared02.fact545
    («conditional_rule.product-compact-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(T0Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact158 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(T1Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1818 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(T2Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1820 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(T25Space (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1822 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact157 fact1824
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(RegularSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1826 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact157 fact1828
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(NormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact740 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact725
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1830
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : PreconnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact727 fact174
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact742 fact2271
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact157 fact2276 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : LocallyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact736 fact181
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact737
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact2280
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h5066 : Nontrivial TopologyByExample.OpcHewittCondensedBernsteinCone := condition1493
  propLogic69 _ _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact727 fact174 fact2091
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact2351 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : TopologyByExample.StronglyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact726 fact2285
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1834
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact2288
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact2290
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact2292
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact2294 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(DiscreteTopology (sp5)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact157 fact2274 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared00.fact735 fact157 fact1841 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic71 _ _ _ _ _ Shared00.fact735 fact157 fact2298
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact730 fact1845
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : CompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact717 fact2105
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ParacompactSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared00.fact735 fact157 Shared00.fact741 fact1848
    («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (Y := (sp75)))

private theorem fact2365 : ¬(T0Space (TopologyByExample.UniformCone (WithTopology Bool ⊤))) :=
  propLogic62 _ _ Shared03.fact598 («conditional_rule.uniform-cone-t0» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(T0Space (sp48)) :=
  propLogic23 _ _ fact2365 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem condition2367 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := by
  have h5099 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := inferInstance
  exact h5099

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(T1Space (sp48)) :=
  have _h5100 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(T2Space (sp48)) :=
  have _h5103 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact2369 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact2370 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(RegularSpace (sp48)) :=
  have _h5110 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic0 _ _ fact2372 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp48)))

private theorem fact2374 : PreirreducibleSpace (sp48) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : TopologyByExample.StronglyConnectedSpace (sp48) :=
  propLogic4 _ _ fact2374 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp48)))

private theorem fact2376 : ¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))) :=
  have _h5122 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (WithTopology Bool
    ⊤)))

private theorem fact2377 : ¬(TopologyByExample.UltraconnectedSpace (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))) :=
  propLogic1 _ _ fact2376 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2378 : ¬(TopologyByExample.UltraconnectedSpace (sp48)) :=
  propLogic23 _ _ fact2377 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(NormalSpace (sp48)) :=
  propLogic8 _ _ _ fact2375 fact2378 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp48)))

private theorem fact2380 : ¬(PreirreducibleSpace (TopologyByExample.UniformCone (WithTopology Bool
    ⊤))) :=
  propLogic0 _ _ fact2376 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2381 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))) :=
  propLogic0 _ _ fact2380 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2382 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp48)) :=
  propLogic23 _ _ fact2381 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic2 _ _ _ fact2374 fact2382 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(PerfectlyNormalSpace (sp48)) :=
  have _h5136 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : PreconnectedSpace (sp48) :=
  propLogic3 _ _ fact2385 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  have _h5143 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : LocallyPathConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : LocallyConnectedSpace (sp48) :=
  propLogic3 _ _ fact2388 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  have _h5150 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2391 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (WithTopology Bool ⊤)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (WithTopology Bool ⊤)))

private theorem fact2392 : PreconnectedSpace (TopologyByExample.UniformCone (WithTopology Bool ⊤))
    :=
  propLogic3 _ _ fact2391 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2393 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))) :=
  have _h5158 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic223 _ _ _ fact2392 fact2393 («conditional_rule.closed-extension-biconnected-reflection»
    (X := (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2395 : ¬(T1Space (TopologyByExample.UniformCone (WithTopology Bool ⊤))) :=
  propLogic62 _ _ Shared03.fact653 («conditional_rule.uniform-cone-t1» (X := (WithTopology Bool ⊤)))

private theorem fact2396 : ¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone (WithTopology
    Bool ⊤))) :=
  propLogic1 _ _ fact2395 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic62 _ _ fact2396 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic1 _ _ fact2368 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TotallyDisconnectedSpace (sp48)) :=
  have _h5170 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TotallySeparatedSpace (sp48)) :=
  have _h5173 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h5176 : Nonempty (TopologyByExample.UniformCone (WithTopology Bool ⊤)) := condition2367
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2402 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))) :=
  have _h5180 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic23 _ _ fact2402 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact2401 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2369 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2405 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp48)))

private theorem fact2407 : CountablyCompactSpace (TopologyByExample.UniformCone (WithTopology Bool
    ⊤)) :=
  propLogic26 _ _ Shared01.fact422 («conditional_rule.uniform-cone-countably-compact» (X :=
    (WithTopology Bool ⊤)))

private theorem fact2408 : CountablyCompactSpace (sp48) :=
  propLogic26 _ _ fact2407 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

private theorem fact2409 : TopologyByExample.CountablyParacompactSpace (sp48) :=
  propLogic4 _ _ fact2408 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic3 _ _ fact2409 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp48)))

private theorem fact2411 : CompactSpace (TopologyByExample.UniformCone (WithTopology Bool ⊤)) :=
  have _h5199 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic3 _ _ Shared03.fact689 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : CompactSpace (sp48) :=
  propLogic26 _ _ fact2411 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ParacompactSpace (sp48) :=
  propLogic4 _ _ fact2412 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : T0Space (sp67) :=
  propLogic26 _ _ Shared02.fact538 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(T1Space (sp67)) :=
  have _h5207 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(T2Space (sp67)) :=
  have _h5210 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(T25Space (sp67)) :=
  propLogic1 _ _ fact2416 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  propLogic0 _ _ fact2417 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(RegularSpace (sp67)) :=
  have _h5217 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(CompletelyRegularSpace (sp67)) :=
  propLogic0 _ _ fact2419 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp67)))

private theorem fact2421 : TopologyByExample.UltraconnectedSpace (sp67) :=
  propLogic26 _ _ Shared02.fact528 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : NormalSpace (sp67) :=
  propLogic3 _ _ fact2421 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp67)))

private theorem fact2423 : PreirreducibleSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.IntegerBroom)))

private theorem fact2424 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.IntegerBroom) :=
  propLogic1 _ _ Shared02.fact524 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.IntegerBroom)))

private theorem fact2425 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp67)) :=
  propLogic23 _ _ fact2424 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic2 _ _ _ fact2423 fact2425 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(PerfectlyNormalSpace (sp67)) :=
  have _h5234 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : TopologyByExample.PathPreconnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : PreconnectedSpace (sp67) :=
  propLogic3 _ _ fact2428 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  have _h5241 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : LocallyPathConnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : LocallyConnectedSpace (sp67) :=
  propLogic3 _ _ fact2431 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  have _h5248 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic223 _ _ _ Shared02.fact530 Shared02.fact516
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic62 _ _ Shared02.fact551 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic4 _ _ fact2423 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic1 _ _ fact2415 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h5259 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h5262 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h5265 : Nonempty TopologyByExample.IntegerBroom := condition1320
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic23 _ _ Shared02.fact547 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(DiscreteTopology (sp67)) :=
  propLogic0 _ _ fact2440 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic0 _ _ fact2416 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp67)))

private theorem fact2444 : Countable (sp67) :=
  propLogic26 _ _ Shared02.fact515 («conditional_rule.closed-extension-countable» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic8 _ _ _ fact2444 fact2441 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (sp67)))

private theorem fact2446 : CountablyCompactSpace (sp67) :=
  propLogic26 _ _ Shared02.fact531 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.IntegerBroom)))

private theorem fact2447 : TopologyByExample.CountablyParacompactSpace (sp67) :=
  propLogic4 _ _ fact2446 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic3 _ _ fact2447 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : CompactSpace (sp67) :=
  propLogic26 _ _ Shared02.fact522 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ParacompactSpace (sp67) :=
  propLogic4 _ _ fact2449 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(T0Space (sp56)) :=
  propLogic13 _ _ fact612 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(T1Space (sp56)) :=
  have _h5290 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(T2Space (sp56)) :=
  have _h5293 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(T25Space (sp56)) :=
  have _h5296 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  have _h5299 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(RegularSpace (sp56)) :=
  have _h5302 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(CompletelyRegularSpace (sp56)) :=
  have _h5305 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : NormalSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic13 _ _ fact1066 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(PerfectlyNormalSpace (sp56)) :=
  have _h5312 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : PreconnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : TopologyByExample.ArcConnectedSpace (sp56) :=
  have _h5319 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := condition635
  propLogic18 _ _ fact627 («conditional_rule.open-extension-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : LocallyConnectedSpace (sp56) :=
  propLogic14 _ _ fact631 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : LocallyPathConnectedSpace (sp56) :=
  propLogic14 _ _ fact608 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic129 _ _ _ fact609 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic182 _ _ _ fact625 fact1629 («conditional_rule.open-extension-biconnected-reflection» (X
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic62 _ _ fact1083 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : TopologyByExample.StronglyConnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  have _h5334 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TotallyDisconnectedSpace (sp56)) :=
  have _h5337 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TotallySeparatedSpace (sp56)) :=
  have _h5340 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(ZeroDimensionalSpace (sp56)) :=
  have _h5343 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic13 _ _ fact1090 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(DiscreteTopology (sp56)) :=
  have _h5348 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  have _h5351 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  have _h5354 : Nonempty TopologyByExample.HewittStarIndiscreteLoop := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

private theorem fact2478 : TopologyByExample.CountablyParacompactSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic3 _ _ fact2478 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : CompactSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ParacompactSpace (sp56) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic182 _ _ _ Shared01.fact163 Shared00.fact463
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.InterlockingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(T0Space (sp76)) :=
  propLogic23 _ _ Shared02.fact1151 («conditional_rule.open-extension-t0» (X := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(T1Space (sp76)) :=
  have _h5369 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(T2Space (sp76)) :=
  have _h5372 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(T25Space (sp76)) :=
  have _h5375 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp76)) :=
  have _h5378 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(RegularSpace (sp76)) :=
  have _h5381 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(CompletelyRegularSpace (sp76)) :=
  have _h5384 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : NormalSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : CompletelyNormalSpace (sp76) :=
  propLogic26 _ _ Shared02.fact1133 («conditional_rule.open-extension-completely-normal» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(PerfectlyNormalSpace (sp76)) :=
  have _h5391 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : PreconnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : TopologyByExample.PathPreconnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : TopologyByExample.ArcConnectedSpace (sp76) :=
  propLogic56 _ _ _ Shared02.fact871 Shared02.fact878
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : LocallyConnectedSpace (sp76) :=
  propLogic26 _ _ Shared02.fact1143 («conditional_rule.open-extension-locally-connected» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : LocallyPathConnectedSpace (sp76) :=
  propLogic26 _ _ Shared02.fact874 («conditional_rule.open-extension-locally-path-connected» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : TopologyByExample.LocallyArcConnectedSpace (sp76) :=
  propLogic58 _ _ _ Shared02.fact873 fact2495
    («conditional_rule.open-extension-locally-arc-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologyByExample.BiconnectedSpace (WithTopology (ℝ) ⊤)) :=
  propLogic66 _ _ _ Shared02.fact871 Shared02.fact876 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic223 _ _ _ Shared00.fact439 fact2499
    («conditional_rule.open-extension-biconnected-reflection» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic62 _ _ Shared00.fact458 («conditional_rule.open-extension-dispersion-point» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : TopologyByExample.StronglyConnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  have _h5414 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TotallyDisconnectedSpace (sp76)) :=
  have _h5417 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(TotallySeparatedSpace (sp76)) :=
  have _h5420 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(ZeroDimensionalSpace (sp76)) :=
  have _h5423 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic23 _ _ Shared00.fact455 («conditional_rule.open-extension-scattered» (X := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(DiscreteTopology (sp76)) :=
  have _h5428 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  have _h5431 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  have _h5434 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (WithTopology
    (ℝ) ⊤)))

private theorem fact2511 : TopologyByExample.CountablyParacompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic3 _ _ fact2511 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : CompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ParacompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : LocallyPathConnectedSpace (sp75) :=
  propLogic26 _ _ Shared03.fact630 («conditional_rule.open-extension-locally-path-connected» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : TopologyByExample.BiconnectedSpace (sp75) :=
    TopologyByExample.DispersionExamples.openExtensionPair_biconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(T0Space (sp80)) :=
  propLogic179 _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(T1Space (sp80)) :=
  propLogic179 _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(T2Space (sp80)) :=
  propLogic179 _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(T25Space (sp80)) :=
  propLogic179 _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : RegularSpace (sp80) :=
  propLogic178 _ _ Shared03.fact704 Shared03.fact704 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : CompletelyRegularSpace (sp80) :=
  propLogic178 _ _ Shared03.fact681 Shared03.fact681 («conditional_rule.sum-completely-regular» (X
    := (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : NormalSpace (sp80) :=
  propLogic178 _ _ Shared03.fact696 Shared03.fact696 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : CompletelyNormalSpace (sp80) :=
  propLogic178 _ _ Shared03.fact676 Shared03.fact676 («conditional_rule.sum-completely-normal» (X
    := (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : PerfectlyNormalSpace (sp80) :=
  propLogic178 _ _ Shared03.fact675 Shared03.fact675 («conditional_rule.sum-perfectly-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(PreconnectedSpace (sp80)) :=
  have _h5467 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5468 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(TopologyByExample.PathPreconnectedSpace (sp80)) :=
  have _h5471 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5472 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.ArcConnectedSpace (sp80)) :=
  propLogic0 _ _ fact2528 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : LocallyConnectedSpace (sp80) :=
  propLogic178 _ _ Shared03.fact631 Shared03.fact631 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : LocallyPathConnectedSpace (sp80) :=
  propLogic178 _ _ Shared03.fact630 Shared03.fact630 («conditional_rule.sum-locally-path-connected»
    (X := (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp80)) :=
  propLogic179 _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.BiconnectedSpace (sp80)) :=
  propLogic0 _ _ fact2527 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.HasDispersionPoint (sp80)) :=
  propLogic8 _ _ _ fact2530 fact2528 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.StronglyConnectedSpace (sp80)) :=
  have _h5487 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5488 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TotallyDisconnectedSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallySeparatedSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ZeroDimensionalSpace (sp80) :=
  propLogic178 _ _ Shared03.fact680 Shared03.fact680 («conditional_rule.sum-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TopologyByExample.ScatteredSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(DiscreteTopology (sp80)) :=
  propLogic179 _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(TopologicalSpace.MetrizableSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool ⊤))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp80)) :=
  propLogic179 _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : TopologyByExample.CountablyMetacompactSpace (sp80) :=
  propLogic178 _ _ Shared03.fact1180 Shared03.fact1180
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : CompactSpace (sp80) :=
  propLogic178 _ _ Shared03.fact689 Shared03.fact689 («conditional_rule.sum-compact» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ParacompactSpace (sp80) :=
  propLogic178 _ _ Shared01.fact428 Shared01.fact428 («conditional_rule.sum-paracompact» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(T0Space (sp79)) :=
  have _h5513 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5514 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(T1Space (sp79)) :=
  have _h5517 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5518 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(T2Space (sp79)) :=
  have _h5521 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5522 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(T25Space (sp79)) :=
  have _h5525 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5526 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp79)) :=
  have _h5529 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5530 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : RegularSpace (sp79) :=
  propLogic133 _ _ Shared03.fact704 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (WithTopology Bool ⊤)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : CompletelyRegularSpace (sp79) :=
  propLogic133 _ _ Shared03.fact681 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : NormalSpace (sp79) :=
  propLogic235 _ _ _ _ _ _ Shared03.fact689 Shared03.fact704 Shared03.fact825 Shared03.fact696
    Shared03.fact1179 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : CompletelyNormalSpace (sp79) :=
  have _h5539 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic43 _ _ _ Shared03.fact596 Shared03.fact676
    («conditional_rule.product-indiscrete-completely-normal» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : PerfectlyNormalSpace (sp79) :=
  have _h5542 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic45 _ _ _ Shared03.fact596 Shared03.fact675
    («conditional_rule.product-indiscrete-left-perfectly-normal» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : PreconnectedSpace (sp79) :=
  propLogic133 _ _ Shared03.fact615 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : TopologyByExample.PathPreconnectedSpace (sp79) :=
  propLogic133 _ _ Shared03.fact634 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact2559 : Countable (sp79) :=
  propLogic133 _ _ Shared03.fact595 Shared03.fact595 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (WithTopology Bool ⊤)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(DiscreteTopology (sp79)) :=
  have _h5553 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

private theorem fact2561 : ¬(Subsingleton (sp79)) :=
  propLogic1 _ _ fact2560 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(TopologyByExample.ArcConnectedSpace (sp79)) :=
  propLogic12 _ _ _ fact2559 fact2561 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : LocallyConnectedSpace (sp79) :=
  propLogic133 _ _ Shared03.fact631 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : LocallyPathConnectedSpace (sp79) :=
  propLogic133 _ _ Shared03.fact630 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact2565 : Cardinal.mk (sp79) < Cardinal.continuum :=
  propLogic133 _ _ Shared01.fact419 Shared01.fact419 (fun h1 h2 ↦
    «conditional_rule.product-cardinality-less-than-c» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)) (h1 := h1) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp79)) :=
  propLogic48 _ _ _ fact2565 fact2560 (fun _ h2 ↦
    «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X := (sp79)) (h2
    := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TopologyByExample.BiconnectedSpace (sp79)) :=
  propLogic132 _ _ Shared03.fact597 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TopologyByExample.HasDispersionPoint (sp79)) :=
  propLogic1 _ _ fact2567 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : TopologyByExample.StronglyConnectedSpace (sp79) :=
  propLogic133 _ _ Shared03.fact624 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp79)) :=
  have _h5572 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5573 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TotallyDisconnectedSpace (sp79)) :=
  have _h5576 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5577 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TotallySeparatedSpace (sp79)) :=
  have _h5580 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5581 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ZeroDimensionalSpace (sp79) :=
  propLogic133 _ _ Shared03.fact680 Shared03.fact680 (fun _ _ ↦
    «conditional_rule.product-zero-dimensional.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologyByExample.ScatteredSpace (sp79)) :=
  have _h5586 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5587 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(TopologicalSpace.MetrizableSpace (sp79)) :=
  have _h5590 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5591 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp79)) :=
  have _h5594 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h5595 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic179 _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : TopologyByExample.CountablyMetacompactSpace (sp79) :=
  propLogic135 _ _ _ Shared03.fact689 Shared03.fact1180
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : CompactSpace (sp79) :=
  propLogic133 _ _ Shared03.fact689 Shared03.fact689 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (WithTopology Bool ⊤)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ParacompactSpace (sp79) :=
  propLogic101 _ _ _ Shared03.fact689 Shared01.fact428
    («conditional_rule.product-compact-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(TopologyByExample.HasDispersionPoint (WithTopology (ℝ) ⊤)) :=
  propLogic1 _ _ fact2499 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (WithTopology (ℝ) ⊤)))

private theorem fact2581 : IndiscreteTopology (WithTopology (Fin 3) ⊤) :=
  (by
    let X := WithTopology (Fin 3) ⊤
    exact (inferInstance))

private theorem fact2582 : ¬(Subsingleton (WithTopology (Fin 3) ⊤)) :=
  have h5608 : Nontrivial (WithTopology (Fin 3) ⊤) := (WithTopology.equiv (Fin 3) ⊤).nontrivial
  let : Nontrivial (WithTopology (Fin 3) ⊤) := h5608
  (by
    let X := WithTopology (Fin 3) ⊤
    let h_nontrivial := h5608
    exact (not_subsingleton X))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(T0Space (WithTopology (Fin 3) ⊤)) :=
  propLogic9 _ _ _ fact2581 fact2582 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(T1Space (WithTopology (Fin 3) ⊤)) :=
  propLogic1 _ _ fact2583 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : CompactSpace (WithTopology (Fin 3) ⊤) :=
  (by
    let X := WithTopology (Fin 3) ⊤
    exact (inferInstance))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : TopologyByExample.BiconnectedSpace (WithTopology (Fin 3) ⊤) :=
    TopologyByExample.DispersionExamples.indiscrete_three_biconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(T2Space (WithTopology (Fin 3) ⊤)) :=
  propLogic204 _ _ _ _ fact2585 fact2586 fact2582 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(T25Space (WithTopology (Fin 3) ⊤)) :=
  propLogic1 _ _ fact2587 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (WithTopology (Fin
    3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.FunctionallyHausdorffSpace (WithTopology (Fin 3)
    ⊤)) :=
  propLogic0 _ _ fact2588 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ZeroDimensionalSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-implies-zero-dimensional» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : CompletelyRegularSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2590 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : RegularSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2591 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (WithTopology (Fin 3) ⊤)))

private theorem fact2593 : TopologyByExample.UltraconnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-implies-ultraconnected» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : NormalSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2593 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : PerfectlyNormalSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : CompletelyNormalSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2595 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : PreconnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2586 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : TopologyByExample.PathPreconnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (WithTopology (Fin 3) ⊤)))

private theorem fact2599 : Countable (WithTopology (Fin 3) ⊤) :=
    TopologyByExample.IndiscreteCardinality.countable (Fin 3)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.ArcConnectedSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic12 _ _ _ fact2599 fact2582 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (WithTopology (Fin 3)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : LocallyPathConnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : LocallyConnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2601 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (WithTopology (Fin 3)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologyByExample.LocallyArcConnectedSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic7 _ _ _ fact2593 fact2600 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TopologyByExample.HasDispersionPoint (WithTopology (Fin 3) ⊤)) :=
    TopologyByExample.DispersionExamples.indiscrete_three_not_dispersion

private theorem fact2605 : PreirreducibleSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2581 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : TopologyByExample.StronglyConnectedSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2605 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(DiscreteTopology (WithTopology (Fin 3) ⊤)) :=
  propLogic8 _ _ _ fact2581 fact2582 (fun _ _ ↦
    «conditional_rule.discrete-indiscrete-implies-subsingleton» (X := (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (WithTopology (Fin 3)
    ⊤)) :=
  propLogic10 _ _ _ fact2601 fact2607 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TotallyDisconnectedSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic9 _ _ _ fact2597 fact2607 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (WithTopology (Fin 3)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(TotallySeparatedSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic1 _ _ fact2587 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologyByExample.ScatteredSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic0 _ _ fact2583 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (WithTopology (Fin
    3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologicalSpace.MetrizableSpace (WithTopology (Fin 3) ⊤)) :=
  propLogic0 _ _ fact2587 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (WithTopology
    (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (WithTopology (Fin 3)
    ⊤)) :=
  propLogic0 _ _ fact2612 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (WithTopology (Fin 3) ⊤)))

private theorem fact2614 : TopologyByExample.CountablyParacompactSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2595 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (WithTopology (Fin 3)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : TopologyByExample.CountablyMetacompactSpace (WithTopology (Fin 3) ⊤) :=
  propLogic3 _ _ fact2614 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (WithTopology (Fin
    3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ParacompactSpace (WithTopology (Fin 3) ⊤) :=
  propLogic4 _ _ fact2585 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (WithTopology (Fin 3) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : TopologyByExample.HasDispersionPoint (WithTopology Bool ⊤) :=
    TopologyByExample.DispersionExamples.indiscrete_pair_dispersion

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : TopologyByExample.BiconnectedSpace (WithTopology Bool ⊤) :=
  propLogic3 _ _ fact2617 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (WithTopology Bool ⊤)))
-- 111101000010000000000000000000: wedge(warsaw-circle, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness26 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact0, fact1, fact2, fact3, fact4,
    fact5, fact6, fact7, fact8, fact9, fact10, fact11, fact12, fact13, fact14, fact15, fact17,
    fact18, fact19, fact20, fact21, fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29,
    fact30⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises26 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦
    (1071 : Nat).testBit i.val) :=
  Core.mk_realises 1071 (dec_true fact0) (dec_true fact1) (dec_true fact2) (dec_true fact3)
    (dec_false fact4) (dec_true fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_true fact10) (dec_false fact11) (dec_false fact12) (dec_false fact13)
    (dec_false fact14) (dec_false fact15) (dec_false fact17) (dec_false fact18) (dec_false fact19)
    (dec_false fact20) (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24)
    (dec_false fact25) (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29)
    (dec_false fact30)

/-- Existence of the indicated topological profile. -/
theorem existsRow26 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1071 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises26⟩
-- 000001000000010000000000000000: sum(indiscrete-pair, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness74 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact31, fact32, fact33, fact34,
    fact35, fact36, fact37, fact38, fact39, fact40, fact43, fact44, fact45, fact46, fact47, fact48,
    fact49, fact50, fact51, fact52, fact53, fact54, fact55, fact56, fact57, fact58, fact59, fact60,
    fact61, fact62⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises74 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (8224 : Nat).testBit i.val) :=
  Core.mk_realises 8224 (dec_false fact31) (dec_false fact32) (dec_false fact33) (dec_false fact34)
    (dec_false fact35) (dec_true fact36) (dec_false fact37) (dec_false fact38) (dec_false fact39)
    (dec_false fact40) (dec_false fact43) (dec_false fact44) (dec_false fact45) (dec_true fact46)
    (dec_false fact47) (dec_false fact48) (dec_false fact49) (dec_false fact50) (dec_false fact51)
    (dec_false fact52) (dec_false fact53) (dec_false fact54) (dec_false fact55) (dec_false fact56)
    (dec_false fact57) (dec_false fact58) (dec_false fact59) (dec_false fact60) (dec_false fact61)
    (dec_false fact62)

/-- Existence of the indicated topological profile. -/
theorem existsRow74 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8224 :
    Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance,
    realises74⟩
-- 111101000000010000000000000000: sum(unit-interval, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness75 : (T0Space ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))
    ∧ (T1Space ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace ((unitInterval)
    ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace ((unitInterval)
    ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (LocallyConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact63, fact64, fact65, fact66,
    fact67, fact68, fact69, fact70, fact71, fact72, fact74, fact75, fact76, fact77, fact78, fact79,
    fact80, fact82, fact83, fact81, fact84, fact85, fact86, fact87, fact88, fact89, fact90, fact91,
    fact92, fact93⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises75 : Core.studyRow ((unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (8239 : Nat).testBit i.val) :=
  Core.mk_realises 8239 (dec_true fact63) (dec_true fact64) (dec_true fact65) (dec_true fact66)
    (dec_false fact67) (dec_true fact68) (dec_false fact69) (dec_false fact70) (dec_false fact71)
    (dec_false fact72) (dec_false fact74) (dec_false fact75) (dec_false fact76) (dec_true fact77)
    (dec_false fact78) (dec_false fact79) (dec_false fact80) (dec_false fact82) (dec_false fact83)
    (dec_false fact81) (dec_false fact84) (dec_false fact85) (dec_false fact86) (dec_false fact87)
    (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92)
    (dec_false fact93)

/-- Existence of the indicated topological profile. -/
theorem existsRow75 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8239 :
    Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises75⟩
-- 000001000010010000000000000000: indiscrete-loop-blowup(hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness93 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact94, fact95, fact96, fact97,
    fact98, fact99, fact100, fact101, fact102, fact103, fact104, fact105, fact106, fact107,
    fact108, fact109, fact110, fact111, fact112, fact113, fact114, fact115, fact116, fact117,
    fact120, fact121, fact122, fact123, fact124, fact125⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises93 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (9248 : Nat).testBit i.val) :=
  Core.mk_realises 9248 (dec_false fact94) (dec_false fact95) (dec_false fact96) (dec_false fact97)
    (dec_false fact98) (dec_true fact99) (dec_false fact100) (dec_false fact101) (dec_false
    fact102) (dec_false fact103) (dec_true fact104) (dec_false fact105) (dec_false fact106)
    (dec_true fact107) (dec_false fact108) (dec_false fact109) (dec_false fact110) (dec_false
    fact111) (dec_false fact112) (dec_false fact113) (dec_false fact114) (dec_false fact115)
    (dec_false fact116) (dec_false fact117) (dec_false fact120) (dec_false fact121) (dec_false
    fact122) (dec_false fact123) (dec_false fact124) (dec_false fact125)

/-- Existence of the indicated topological profile. -/
theorem existsRow93 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9248 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittTPDRudinBernstein.Space)),
    inferInstance, realises93⟩
-- 111101000010010000000000000000: wedge(unit-interval, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness94 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact126, fact127, fact128, fact129,
    fact130, fact131, fact132, fact133, fact134, fact135, fact136, fact137, fact138, fact139,
    fact140, fact141, fact142, fact143, fact144, fact145, fact146, fact147, fact148, fact149,
    fact150, fact151, fact152, fact153, fact154, fact155⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises94 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (9263 : Nat).testBit i.val) :=
  Core.mk_realises 9263 (dec_true fact126) (dec_true fact127) (dec_true fact128) (dec_true fact129)
    (dec_false fact130) (dec_true fact131) (dec_false fact132) (dec_false fact133) (dec_false
    fact134) (dec_false fact135) (dec_true fact136) (dec_false fact137) (dec_false fact138)
    (dec_true fact139) (dec_false fact140) (dec_false fact141) (dec_false fact142) (dec_false
    fact143) (dec_false fact144) (dec_false fact145) (dec_false fact146) (dec_false fact147)
    (dec_false fact148) (dec_false fact149) (dec_false fact150) (dec_false fact151) (dec_false
    fact152) (dec_false fact153) (dec_false fact154) (dec_false fact155)

/-- Existence of the indicated topological profile. -/
theorem existsRow94 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9263 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises94⟩
-- 000000011010010000000000000000: wedge( mixed-ray, wedge( indiscrete-pair-open-extension,
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness102 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))))) := ⟨fact160, fact161, fact162, fact163, fact164,
    fact165, fact166, fact169, fact172, fact173, fact176, fact178, fact180, fact183, fact185,
    fact187, fact190, fact191, fact192, fact193, fact194, fact195, fact196, fact197, fact198,
    fact199, fact200, fact201, fact202, fact203⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises102 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (9600 : Nat).testBit i.val) :=
  Core.mk_realises 9600 (dec_false fact160) (dec_false fact161) (dec_false fact162) (dec_false
    fact163) (dec_false fact164) (dec_false fact165) (dec_false fact166) (dec_true fact169)
    (dec_true fact172) (dec_false fact173) (dec_true fact176) (dec_false fact178) (dec_false
    fact180) (dec_true fact183) (dec_false fact185) (dec_false fact187) (dec_false fact190)
    (dec_false fact191) (dec_false fact192) (dec_false fact193) (dec_false fact194) (dec_false
    fact195) (dec_false fact196) (dec_false fact197) (dec_false fact198) (dec_false fact199)
    (dec_false fact200) (dec_false fact201) (dec_false fact202) (dec_false fact203)

/-- Existence of the indicated topological profile. -/
theorem existsRow102 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9600 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises102⟩
-- 000001000011010000000000000000: indiscrete-tail-blowup(uniform-cone(hewitt-tpd-rudin-bernstein))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness109 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) := ⟨fact205, fact206, fact210, fact211,
    fact212, fact214, fact216, fact218, fact220, fact222, fact224, fact208, fact209, fact226,
    fact228, fact229, fact230, fact231, fact232, fact233, fact234, fact235, fact236, fact237,
    fact240, fact241, fact242, fact244, fact246, fact248⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises109 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))) = (fun i ↦
    (11296 : Nat).testBit i.val) :=
  Core.mk_realises 11296 (dec_false fact205) (dec_false fact206) (dec_false fact210) (dec_false
    fact211) (dec_false fact212) (dec_true fact214) (dec_false fact216) (dec_false fact218)
    (dec_false fact220) (dec_false fact222) (dec_true fact224) (dec_true fact208) (dec_false
    fact209) (dec_true fact226) (dec_false fact228) (dec_false fact229) (dec_false fact230)
    (dec_false fact231) (dec_false fact232) (dec_false fact233) (dec_false fact234) (dec_false
    fact235) (dec_false fact236) (dec_false fact237) (dec_false fact240) (dec_false fact241)
    (dec_false fact242) (dec_false fact244) (dec_false fact246) (dec_false fact248)

/-- Existence of the indicated topological profile. -/
theorem existsRow109 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11296
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))), inferInstance, realises109⟩
-- 000001000011110000000000000000: indiscrete-loop-blowup(uniform-cone(hewitt-tpd-rudin-bernstein))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness123 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))))) := ⟨fact249, fact250, fact251, fact252,
    fact253, fact254, fact255, fact256, fact257, fact258, fact259, fact260, fact262, fact263,
    fact264, fact265, fact266, fact267, fact268, fact269, fact270, fact271, fact272, fact273,
    fact275, fact276, fact277, fact278, fact279, fact280⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises123 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))) = (fun i ↦
    (15392 : Nat).testBit i.val) :=
  Core.mk_realises 15392 (dec_false fact249) (dec_false fact250) (dec_false fact251) (dec_false
    fact252) (dec_false fact253) (dec_true fact254) (dec_false fact255) (dec_false fact256)
    (dec_false fact257) (dec_false fact258) (dec_true fact259) (dec_true fact260) (dec_true
    fact262) (dec_true fact263) (dec_false fact264) (dec_false fact265) (dec_false fact266)
    (dec_false fact267) (dec_false fact268) (dec_false fact269) (dec_false fact270) (dec_false
    fact271) (dec_false fact272) (dec_false fact273) (dec_false fact275) (dec_false fact276)
    (dec_false fact277) (dec_false fact278) (dec_false fact279) (dec_false fact280)

/-- Existence of the indicated topological profile. -/
theorem existsRow123 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15392
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))), inferInstance, realises123⟩
-- 111101000011110000000000000000: uniform-cone(hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness124 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact281, fact282, fact283, fact284,
    fact285, fact213, fact215, fact217, fact219, fact221, fact223, fact207, fact261, fact225,
    fact227, fact286, fact287, fact288, fact289, fact291, fact294, fact295, fact296, fact297,
    fact293, fact292, fact298, fact243, fact245, fact247⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises124 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (15407 : Nat).testBit i.val) :=
  Core.mk_realises 15407 (dec_true fact281) (dec_true fact282) (dec_true fact283) (dec_true
    fact284) (dec_false fact285) (dec_true fact213) (dec_false fact215) (dec_false fact217)
    (dec_false fact219) (dec_false fact221) (dec_true fact223) (dec_true fact207) (dec_true
    fact261) (dec_true fact225) (dec_false fact227) (dec_false fact286) (dec_false fact287)
    (dec_false fact288) (dec_false fact289) (dec_false fact291) (dec_false fact294) (dec_false
    fact295) (dec_false fact296) (dec_false fact297) (dec_false fact293) (dec_false fact292)
    (dec_false fact298) (dec_false fact243) (dec_false fact245) (dec_false fact247)

/-- Existence of the indicated topological profile. -/
theorem existsRow124 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15407
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space)),
    inferInstance, realises124⟩
-- 100000000011111000000000000000: wedge(radial-plane, open-extension(hewitt-star-doubled-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness159 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) := ⟨fact299,
    fact300, fact301, fact302, fact303, fact304, fact305, fact306, fact307, fact308, fact309,
    fact310, fact311, fact312, fact313, fact314, fact316, fact317, fact315, fact318, fact319,
    fact320, fact321, fact322, fact323, fact324, fact325, fact326, fact327, fact328⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises159 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) = (fun i ↦ (31745 : Nat).testBit i.val) :=
  Core.mk_realises 31745 (dec_true fact299) (dec_false fact300) (dec_false fact301) (dec_false
    fact302) (dec_false fact303) (dec_false fact304) (dec_false fact305) (dec_false fact306)
    (dec_false fact307) (dec_false fact308) (dec_true fact309) (dec_true fact310) (dec_true
    fact311) (dec_true fact312) (dec_true fact313) (dec_false fact314) (dec_false fact316)
    (dec_false fact317) (dec_false fact315) (dec_false fact318) (dec_false fact319) (dec_false
    fact320) (dec_false fact321) (dec_false fact322) (dec_false fact323) (dec_false fact324)
    (dec_false fact325) (dec_false fact326) (dec_false fact327) (dec_false fact328)

/-- Existence of the indicated topological profile. -/
theorem existsRow159 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31745
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))), inferInstance,
    realises159⟩
-- 110000000011111000000000000000: wedge(radial-plane, hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness160 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact329, fact330, fact331, fact332, fact333,
    fact334, fact335, fact336, fact337, fact338, fact339, fact340, fact341, fact342, fact343,
    fact344, fact346, fact347, fact348, fact349, fact350, fact351, fact352, fact353, fact354,
    fact355, fact356, fact357, fact358, fact359⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises160 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)) = (fun i ↦ (31747
    : Nat).testBit i.val) :=
  Core.mk_realises 31747 (dec_true fact329) (dec_true fact330) (dec_false fact331) (dec_false
    fact332) (dec_false fact333) (dec_false fact334) (dec_false fact335) (dec_false fact336)
    (dec_false fact337) (dec_false fact338) (dec_true fact339) (dec_true fact340) (dec_true
    fact341) (dec_true fact342) (dec_true fact343) (dec_false fact344) (dec_false fact346)
    (dec_false fact347) (dec_false fact348) (dec_false fact349) (dec_false fact350) (dec_false
    fact351) (dec_false fact352) (dec_false fact353) (dec_false fact354) (dec_false fact355)
    (dec_false fact356) (dec_false fact357) (dec_false fact358) (dec_false fact359)

/-- Existence of the indicated topological profile. -/
theorem existsRow160 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31747
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittStarDoubledCircle)), inferInstance, realises160⟩
-- 000000000011111100000000000000: product(radial-plane, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness191 : (¬(T0Space ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(NormalSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ)
    ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology
    (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RadialPlane)
    × (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RadialPlane)
    × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.RadialPlane) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane)
    × (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(CompactSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)))) := ⟨fact362,
    fact363, fact364, fact365, fact366, fact367, fact368, fact369, fact370, fact371, fact372,
    fact373, fact374, fact375, fact376, fact377, fact378, fact379, fact380, fact381, fact382,
    fact383, fact384, fact385, fact386, fact387, fact388, fact389, fact390, fact391⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises191 : Core.studyRow ((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)) =
    (fun i ↦ (64512 : Nat).testBit i.val) :=
  Core.mk_realises 64512 (dec_false fact362) (dec_false fact363) (dec_false fact364) (dec_false
    fact365) (dec_false fact366) (dec_false fact367) (dec_false fact368) (dec_false fact369)
    (dec_false fact370) (dec_false fact371) (dec_true fact372) (dec_true fact373) (dec_true
    fact374) (dec_true fact375) (dec_true fact376) (dec_true fact377) (dec_false fact378)
    (dec_false fact379) (dec_false fact380) (dec_false fact381) (dec_false fact382) (dec_false
    fact383) (dec_false fact384) (dec_false fact385) (dec_false fact386) (dec_false fact387)
    (dec_false fact388) (dec_false fact389) (dec_false fact390) (dec_false fact391)

/-- Existence of the indicated topological profile. -/
theorem existsRow191 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64512
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)), inferInstance, realises191⟩
-- 111101000010000000100000000000: wedge(hewitt-condensed-comb, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness219 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact392, fact393, fact394, fact395,
    fact396, fact397, fact398, fact399, fact400, fact401, fact402, fact403, fact404, fact405,
    fact406, fact407, fact408, fact409, fact410, fact411, fact412, fact413, fact414, fact415,
    fact416, fact417, fact418, fact419, fact420, fact421⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises219 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)) =
    (fun i ↦ (263215 : Nat).testBit i.val) :=
  Core.mk_realises 263215 (dec_true fact392) (dec_true fact393) (dec_true fact394) (dec_true
    fact395) (dec_false fact396) (dec_true fact397) (dec_false fact398) (dec_false fact399)
    (dec_false fact400) (dec_false fact401) (dec_true fact402) (dec_false fact403) (dec_false
    fact404) (dec_false fact405) (dec_false fact406) (dec_false fact407) (dec_false fact408)
    (dec_false fact409) (dec_true fact410) (dec_false fact411) (dec_false fact412) (dec_false
    fact413) (dec_false fact414) (dec_false fact415) (dec_false fact416) (dec_false fact417)
    (dec_false fact418) (dec_false fact419) (dec_false fact420) (dec_false fact421)

/-- Existence of the indicated topological profile. -/
theorem existsRow219 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263215
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises219⟩
-- 100000000011000000100000000000: wedge(integer-broom, closed-extension(real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness221 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))))) := ⟨fact422, fact423, fact424, fact425, fact426,
    fact427, fact428, fact429, fact430, fact431, fact432, fact433, fact434, fact435, fact436,
    fact437, fact440, fact439, fact441, fact442, fact443, fact444, fact445, fact446, fact447,
    fact448, fact449, fact450, fact451, fact452⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises221 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))) = (fun i ↦ (265217 :
    Nat).testBit i.val) :=
  Core.mk_realises 265217 (dec_true fact422) (dec_false fact423) (dec_false fact424) (dec_false
    fact425) (dec_false fact426) (dec_false fact427) (dec_false fact428) (dec_false fact429)
    (dec_false fact430) (dec_false fact431) (dec_true fact432) (dec_true fact433) (dec_false
    fact434) (dec_false fact435) (dec_false fact436) (dec_false fact437) (dec_false fact440)
    (dec_false fact439) (dec_true fact441) (dec_false fact442) (dec_false fact443) (dec_false
    fact444) (dec_false fact445) (dec_false fact446) (dec_false fact447) (dec_false fact448)
    (dec_false fact449) (dec_false fact450) (dec_false fact451) (dec_false fact452)

/-- Existence of the indicated topological profile. -/
theorem existsRow221 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265217
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (ℝ))), inferInstance, realises221⟩
-- 000001000011000000100000000000: wedge( hewitt-star-indiscrete-tail, wedge(
--   hewitt-condensed-rudin-arc, hewitt-condensed-comb))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness223 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))) := ⟨fact463, fact465, fact466, fact467, fact470,
    fact471, fact473, fact476, fact478, fact480, fact481, fact482, fact483, fact484, fact485,
    fact487, fact489, fact490, fact491, fact495, fact497, fact499, fact501, fact503, fact504,
    fact506, fact508, fact509, fact511, fact513⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises223 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))) = (fun i
    ↦ (265248 : Nat).testBit i.val) :=
  Core.mk_realises 265248 (dec_false fact463) (dec_false fact465) (dec_false fact466) (dec_false
    fact467) (dec_false fact470) (dec_true fact471) (dec_false fact473) (dec_false fact476)
    (dec_false fact478) (dec_false fact480) (dec_true fact481) (dec_true fact482) (dec_false
    fact483) (dec_false fact484) (dec_false fact485) (dec_false fact487) (dec_false fact489)
    (dec_false fact490) (dec_true fact491) (dec_false fact495) (dec_false fact497) (dec_false
    fact499) (dec_false fact501) (dec_false fact503) (dec_false fact504) (dec_false fact506)
    (dec_false fact508) (dec_false fact509) (dec_false fact511) (dec_false fact513)

/-- Existence of the indicated topological profile. -/
theorem existsRow223 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265248
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))), inferInstance, realises223⟩
-- 000001000010010000100000000000: product(hewitt-tpd-rudin-bernstein, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness244 : (¬(T0Space ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(T2Space ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(T25Space ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool
    ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool
    ⊤)))) := ⟨fact514, fact515, fact516, fact517, fact518, fact519, fact520, fact521, fact522,
    fact523, fact524, fact525, fact526, fact527, fact528, fact529, fact530, fact531, fact532,
    fact533, fact534, fact535, fact536, fact537, fact538, fact539, fact540, fact541, fact542,
    fact543⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises244 : Core.studyRow ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (271392 : Nat).testBit i.val) :=
  Core.mk_realises 271392 (dec_false fact514) (dec_false fact515) (dec_false fact516) (dec_false
    fact517) (dec_false fact518) (dec_true fact519) (dec_false fact520) (dec_false fact521)
    (dec_false fact522) (dec_false fact523) (dec_true fact524) (dec_false fact525) (dec_false
    fact526) (dec_true fact527) (dec_false fact528) (dec_false fact529) (dec_false fact530)
    (dec_false fact531) (dec_true fact532) (dec_false fact533) (dec_false fact534) (dec_false
    fact535) (dec_false fact536) (dec_false fact537) (dec_false fact538) (dec_false fact539)
    (dec_false fact540) (dec_false fact541) (dec_false fact542) (dec_false fact543)

/-- Existence of the indicated topological profile. -/
theorem existsRow244 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271392
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittTPDRudinBernstein.Space) × (WithTopology Bool ⊤)), inferInstance,
    realises244⟩
-- 000001000011010000100000000000: wedge( hewitt-star-indiscrete-tail, wedge(
--   hewitt-condensed-bernstein-cone, hewitt-condensed-rudin-arc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness249 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))) := ⟨fact545, fact546, fact547, fact548,
    fact549, fact550, fact551, fact552, fact553, fact554, fact555, fact556, fact557, fact559,
    fact560, fact561, fact562, fact563, fact564, fact565, fact566, fact567, fact568, fact569,
    fact570, fact571, fact572, fact573, fact574, fact575⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises249 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    = (fun i ↦ (273440 : Nat).testBit i.val) :=
  Core.mk_realises 273440 (dec_false fact545) (dec_false fact546) (dec_false fact547) (dec_false
    fact548) (dec_false fact549) (dec_true fact550) (dec_false fact551) (dec_false fact552)
    (dec_false fact553) (dec_false fact554) (dec_true fact555) (dec_true fact556) (dec_false
    fact557) (dec_true fact559) (dec_false fact560) (dec_false fact561) (dec_false fact562)
    (dec_false fact563) (dec_true fact564) (dec_false fact565) (dec_false fact566) (dec_false
    fact567) (dec_false fact568) (dec_false fact569) (dec_false fact570) (dec_false fact571)
    (dec_false fact572) (dec_false fact573) (dec_false fact574) (dec_false fact575)

/-- Existence of the indicated topological profile. -/
theorem existsRow249 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273440
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))), inferInstance, realises249⟩
-- 000001000011011000100000000000: wedge(hewitt-condensed-rudin-arc, hewitt-star-indiscrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness268 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)))) := ⟨fact576, fact577, fact578, fact579,
    fact580, fact581, fact582, fact583, fact584, fact585, fact586, fact587, fact588, fact589,
    fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598, fact599,
    fact600, fact601, fact602, fact603, fact604, fact605⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises268 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)) =
    (fun i ↦ (289824 : Nat).testBit i.val) :=
  Core.mk_realises 289824 (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_false
    fact579) (dec_false fact580) (dec_true fact581) (dec_false fact582) (dec_false fact583)
    (dec_false fact584) (dec_false fact585) (dec_true fact586) (dec_true fact587) (dec_false
    fact588) (dec_true fact589) (dec_true fact590) (dec_false fact591) (dec_false fact592)
    (dec_false fact593) (dec_true fact594) (dec_false fact595) (dec_false fact596) (dec_false
    fact597) (dec_false fact598) (dec_false fact599) (dec_false fact600) (dec_false fact601)
    (dec_false fact602) (dec_false fact603) (dec_false fact604) (dec_false fact605)

/-- Existence of the indicated topological profile. -/
theorem existsRow268 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289824
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteTail)), inferInstance, realises268⟩
-- 000000000011111000100000000000: wedge(cofinite-with-discrete-tail, hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness273 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)))) :=
    ⟨fact613, fact615, fact616, fact617, fact618, fact619, fact620, fact621, fact622, fact623,
    fact626, fact629, fact630, fact632, fact633, fact634, fact636, fact637, fact638, fact639,
    fact640, fact641, fact642, fact643, fact644, fact645, fact646, fact647, fact648, fact649⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises273 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)) =
    (fun i ↦ (293888 : Nat).testBit i.val) :=
  Core.mk_realises 293888 (dec_false fact613) (dec_false fact615) (dec_false fact616) (dec_false
    fact617) (dec_false fact618) (dec_false fact619) (dec_false fact620) (dec_false fact621)
    (dec_false fact622) (dec_false fact623) (dec_true fact626) (dec_true fact629) (dec_true
    fact630) (dec_true fact632) (dec_true fact633) (dec_false fact634) (dec_false fact636)
    (dec_false fact637) (dec_true fact638) (dec_false fact639) (dec_false fact640) (dec_false
    fact641) (dec_false fact642) (dec_false fact643) (dec_false fact644) (dec_false fact645)
    (dec_false fact646) (dec_false fact647) (dec_false fact648) (dec_false fact649)

/-- Existence of the indicated topological profile. -/
theorem existsRow273 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (293888
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittStarIndiscreteLoop)), inferInstance, realises273⟩
-- 000001000011111000100000000000: wedge(hewitt-condensed-rudin-arc, hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness276 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)))) := ⟨fact650, fact651, fact652, fact653,
    fact654, fact655, fact656, fact657, fact658, fact659, fact660, fact661, fact662, fact663,
    fact664, fact665, fact666, fact667, fact668, fact669, fact670, fact671, fact672, fact673,
    fact674, fact675, fact676, fact677, fact678, fact679⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises276 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)) =
    (fun i ↦ (293920 : Nat).testBit i.val) :=
  Core.mk_realises 293920 (dec_false fact650) (dec_false fact651) (dec_false fact652) (dec_false
    fact653) (dec_false fact654) (dec_true fact655) (dec_false fact656) (dec_false fact657)
    (dec_false fact658) (dec_false fact659) (dec_true fact660) (dec_true fact661) (dec_true
    fact662) (dec_true fact663) (dec_true fact664) (dec_false fact665) (dec_false fact666)
    (dec_false fact667) (dec_true fact668) (dec_false fact669) (dec_false fact670) (dec_false
    fact671) (dec_false fact672) (dec_false fact673) (dec_false fact674) (dec_false fact675)
    (dec_false fact676) (dec_false fact677) (dec_false fact678) (dec_false fact679)

/-- Existence of the indicated topological profile. -/
theorem existsRow276 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (293920
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarIndiscreteLoop)), inferInstance, realises276⟩
-- 110000000011011100100000000000: wedge(hewitt-condensed-rudin-arc, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness283 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)))) := ⟨fact680, fact681, fact682, fact683, fact684,
    fact685, fact686, fact687, fact688, fact689, fact690, fact691, fact692, fact693, fact694,
    fact695, fact697, fact698, fact699, fact700, fact701, fact702, fact703, fact704, fact705,
    fact706, fact707, fact708, fact709, fact710⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises283 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)) = (fun i ↦
    (322563 : Nat).testBit i.val) :=
  Core.mk_realises 322563 (dec_true fact680) (dec_true fact681) (dec_false fact682) (dec_false
    fact683) (dec_false fact684) (dec_false fact685) (dec_false fact686) (dec_false fact687)
    (dec_false fact688) (dec_false fact689) (dec_true fact690) (dec_true fact691) (dec_false
    fact692) (dec_true fact693) (dec_true fact694) (dec_true fact695) (dec_false fact697)
    (dec_false fact698) (dec_true fact699) (dec_false fact700) (dec_false fact701) (dec_false
    fact702) (dec_false fact703) (dec_false fact704) (dec_false fact705) (dec_false fact706)
    (dec_false fact707) (dec_false fact708) (dec_false fact709) (dec_false fact710)

/-- Existence of the indicated topological profile. -/
theorem existsRow283 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (322563
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittTelophase)), inferInstance, realises283⟩
-- 111101000000000000010000000000: sum(omega-one, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness301 : (T0Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact711, fact712, fact713, fact714,
    fact715, fact716, fact717, fact718, fact719, fact720, fact722, fact723, fact724, fact725,
    fact726, fact727, fact728, fact729, fact730, fact731, fact732, fact733, fact734, fact735,
    fact736, fact737, fact738, fact739, fact740, fact741⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises301 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (524335 : Nat).testBit i.val) :=
  Core.mk_realises 524335 (dec_true fact711) (dec_true fact712) (dec_true fact713) (dec_true
    fact714) (dec_false fact715) (dec_true fact716) (dec_false fact717) (dec_false fact718)
    (dec_false fact719) (dec_false fact720) (dec_false fact722) (dec_false fact723) (dec_false
    fact724) (dec_false fact725) (dec_false fact726) (dec_false fact727) (dec_false fact728)
    (dec_false fact729) (dec_false fact730) (dec_true fact731) (dec_false fact732) (dec_false
    fact733) (dec_false fact734) (dec_false fact735) (dec_false fact736) (dec_false fact737)
    (dec_false fact738) (dec_false fact739) (dec_false fact740) (dec_false fact741)

/-- Existence of the indicated topological profile. -/
theorem existsRow301 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524335
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)),
    inferInstance, realises301⟩
-- 111101000010000000010000000000: product(hewitt-tpd-rudin-bernstein, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness310 : (T0Space ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (T2Space ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T25Space
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (RegularSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (PreconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space)
    × (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)))) := ⟨fact742, fact743, fact744, fact745, fact747,
    fact748, fact749, fact750, fact751, fact752, fact753, fact754, fact755, fact756, fact757,
    fact758, fact759, fact760, fact761, fact762, fact763, fact764, fact765, fact766, fact767,
    fact768, fact769, fact770, fact771, fact772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises310 : Core.studyRow ((TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (525359 : Nat).testBit i.val) :=
  Core.mk_realises 525359 (dec_true fact742) (dec_true fact743) (dec_true fact744) (dec_true
    fact745) (dec_false fact747) (dec_true fact748) (dec_false fact749) (dec_false fact750)
    (dec_false fact751) (dec_false fact752) (dec_true fact753) (dec_false fact754) (dec_false
    fact755) (dec_false fact756) (dec_false fact757) (dec_false fact758) (dec_false fact759)
    (dec_false fact760) (dec_false fact761) (dec_true fact762) (dec_false fact763) (dec_false
    fact764) (dec_false fact765) (dec_false fact766) (dec_false fact767) (dec_false fact768)
    (dec_false fact769) (dec_false fact770) (dec_false fact771) (dec_false fact772)

/-- Existence of the indicated topological profile. -/
theorem existsRow310 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525359
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittTPDRudinBernstein.Space) × (TopologyByExample.KnasterKuratowskiFan)),
    inferInstance, realises310⟩
-- 110000000000010000010000000000: sum(cofinite-naturals, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness315 : (T0Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(RegularSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact773, fact774, fact775,
    fact776, fact777, fact778, fact779, fact780, fact781, fact782, fact784, fact785, fact786,
    fact787, fact788, fact789, fact790, fact791, fact792, fact793, fact794, fact795, fact796,
    fact797, fact798, fact799, fact800, fact801, fact802, fact803⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises315 : Core.studyRow ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (532483 : Nat).testBit i.val) :=
  Core.mk_realises 532483 (dec_true fact773) (dec_true fact774) (dec_false fact775) (dec_false
    fact776) (dec_false fact777) (dec_false fact778) (dec_false fact779) (dec_false fact780)
    (dec_false fact781) (dec_false fact782) (dec_false fact784) (dec_false fact785) (dec_false
    fact786) (dec_true fact787) (dec_false fact788) (dec_false fact789) (dec_false fact790)
    (dec_false fact791) (dec_false fact792) (dec_true fact793) (dec_false fact794) (dec_false
    fact795) (dec_false fact796) (dec_false fact797) (dec_false fact798) (dec_false fact799)
    (dec_false fact800) (dec_false fact801) (dec_false fact802) (dec_false fact803)

/-- Existence of the indicated topological profile. -/
theorem existsRow315 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532483
    : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance,
    realises315⟩
-- 111000000000010000010000000000: sum(kirch-space, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness316 : (T0Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(T25Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact804, fact805, fact806, fact807,
    fact808, fact809, fact810, fact811, fact812, fact813, fact815, fact816, fact817, fact818,
    fact819, fact820, fact821, fact822, fact823, fact824, fact825, fact826, fact827, fact828,
    fact829, fact830, fact831, fact832, fact833, fact834⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises316 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (532487 : Nat).testBit i.val) :=
  Core.mk_realises 532487 (dec_true fact804) (dec_true fact805) (dec_true fact806) (dec_false
    fact807) (dec_false fact808) (dec_false fact809) (dec_false fact810) (dec_false fact811)
    (dec_false fact812) (dec_false fact813) (dec_false fact815) (dec_false fact816) (dec_false
    fact817) (dec_true fact818) (dec_false fact819) (dec_false fact820) (dec_false fact821)
    (dec_false fact822) (dec_false fact823) (dec_true fact824) (dec_false fact825) (dec_false
    fact826) (dec_false fact827) (dec_false fact828) (dec_false fact829) (dec_false fact830)
    (dec_false fact831) (dec_false fact832) (dec_false fact833) (dec_false fact834)

/-- Existence of the indicated topological profile. -/
theorem existsRow316 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532487
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)),
    inferInstance, realises316⟩
-- 111101000000010000010000000000: sum(hewitt-tpd-rudin-bernstein, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness319 : (T0Space ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T2Space
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T25Space
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (RegularSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittTPDRudinBernstein.Space)
    ⊕ (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact835, fact836, fact837, fact838,
    fact839, fact840, fact841, fact842, fact843, fact844, fact845, fact846, fact847, fact848,
    fact849, fact850, fact851, fact852, fact853, fact854, fact855, fact856, fact857, fact858,
    fact859, fact860, fact861, fact862, fact863, fact864⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises319 : Core.studyRow ((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (532527 : Nat).testBit i.val) :=
  Core.mk_realises 532527 (dec_true fact835) (dec_true fact836) (dec_true fact837) (dec_true
    fact838) (dec_false fact839) (dec_true fact840) (dec_false fact841) (dec_false fact842)
    (dec_false fact843) (dec_false fact844) (dec_false fact845) (dec_false fact846) (dec_false
    fact847) (dec_true fact848) (dec_false fact849) (dec_false fact850) (dec_false fact851)
    (dec_false fact852) (dec_false fact853) (dec_true fact854) (dec_false fact855) (dec_false
    fact856) (dec_false fact857) (dec_false fact858) (dec_false fact859) (dec_false fact860)
    (dec_false fact861) (dec_false fact862) (dec_false fact863) (dec_false fact864)

/-- Existence of the indicated topological profile. -/
theorem existsRow319 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532527
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises319⟩
-- 110000000010010000110000000000: wedge(cofinite-naturals, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness355 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact865, fact866, fact867, fact868,
    fact869, fact870, fact871, fact872, fact873, fact874, fact875, fact876, fact877, fact878,
    fact879, fact880, fact881, fact882, fact883, fact884, fact885, fact886, fact887, fact888,
    fact889, fact890, fact891, fact892, fact893, fact894⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises355 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)) = (fun i ↦ (795651 : Nat).testBit i.val) :=
  Core.mk_realises 795651 (dec_true fact865) (dec_true fact866) (dec_false fact867) (dec_false
    fact868) (dec_false fact869) (dec_false fact870) (dec_false fact871) (dec_false fact872)
    (dec_false fact873) (dec_false fact874) (dec_true fact875) (dec_false fact876) (dec_false
    fact877) (dec_true fact878) (dec_false fact879) (dec_false fact880) (dec_false fact881)
    (dec_false fact882) (dec_true fact883) (dec_true fact884) (dec_false fact885) (dec_false
    fact886) (dec_false fact887) (dec_false fact888) (dec_false fact889) (dec_false fact890)
    (dec_false fact891) (dec_false fact892) (dec_false fact893) (dec_false fact894)

/-- Existence of the indicated topological profile. -/
theorem existsRow355 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (795651
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises355⟩
-- 111000000010010000110000000000: wedge(hewitt-tpd-rudin-bernstein, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness356 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KirchSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)))) :=
    ⟨fact895, fact896, fact897, fact898, fact899, fact900, fact901, fact902, fact903, fact904,
    fact905, fact906, fact907, fact908, fact909, fact910, fact911, fact912, fact913, fact914,
    fact915, fact916, fact917, fact918, fact919, fact920, fact921, fact922, fact923, fact924⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises356 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)) = (fun i ↦
    (795655 : Nat).testBit i.val) :=
  Core.mk_realises 795655 (dec_true fact895) (dec_true fact896) (dec_true fact897) (dec_false
    fact898) (dec_false fact899) (dec_false fact900) (dec_false fact901) (dec_false fact902)
    (dec_false fact903) (dec_false fact904) (dec_true fact905) (dec_false fact906) (dec_false
    fact907) (dec_true fact908) (dec_false fact909) (dec_false fact910) (dec_false fact911)
    (dec_false fact912) (dec_true fact913) (dec_true fact914) (dec_false fact915) (dec_false
    fact916) (dec_false fact917) (dec_false fact918) (dec_false fact919) (dec_false fact920)
    (dec_false fact921) (dec_false fact922) (dec_false fact923) (dec_false fact924)

/-- Existence of the indicated topological profile. -/
theorem existsRow356 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (795655
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KirchSpace)), inferInstance, realises356⟩
-- 111101000010010000110000000000: hewitt-tpd-rudin-bernstein

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness358 : (T0Space TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (T1Space
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (T2Space
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (T25Space
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (RegularSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(NormalSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (PreconnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.HewittTPDRudinBernstein.Space))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.HewittTPDRudinBernstein.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.HewittTPDRudinBernstein.Space)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.HewittTPDRudinBernstein.Space) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(CompactSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittTPDRudinBernstein.Space)) := ⟨Shared03.fact314, Shared03.fact313,
    Shared03.fact329, Shared03.fact328, Shared03.fact315, Shared03.fact325, Shared03.fact316,
    Shared03.fact311, Shared03.fact312, Shared03.fact322, Shared03.fact307, Shared03.fact299,
    Shared03.fact300, Shared03.fact305, Shared03.fact308, Shared03.fact321, fact927,
    Shared03.fact320, Shared03.fact306, Shared03.fact297, Shared03.fact326, Shared03.fact330,
    Shared03.fact331, Shared03.fact327, Shared03.fact317, Shared03.fact323, Shared03.fact309,
    Shared03.fact301, Shared03.fact304, Shared03.fact324⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises358 : Core.studyRow (TopologyByExample.HewittTPDRudinBernstein.Space) = (fun i ↦
    (795695 : Nat).testBit i.val) :=
  Core.mk_realises 795695 (dec_true Shared03.fact314) (dec_true Shared03.fact313) (dec_true
    Shared03.fact329) (dec_true Shared03.fact328) (dec_false Shared03.fact315) (dec_true
    Shared03.fact325) (dec_false Shared03.fact316) (dec_false Shared03.fact311) (dec_false
    Shared03.fact312) (dec_false Shared03.fact322) (dec_true Shared03.fact307) (dec_false
    Shared03.fact299) (dec_false Shared03.fact300) (dec_true Shared03.fact305) (dec_false
    Shared03.fact308) (dec_false Shared03.fact321) (dec_false fact927) (dec_false Shared03.fact320)
    (dec_true Shared03.fact306) (dec_true Shared03.fact297) (dec_false Shared03.fact326) (dec_false
    Shared03.fact330) (dec_false Shared03.fact331) (dec_false Shared03.fact327) (dec_false
    Shared03.fact317) (dec_false Shared03.fact323) (dec_false Shared03.fact309) (dec_false
    Shared03.fact301) (dec_false Shared03.fact304) (dec_false Shared03.fact324)

/-- Existence of the indicated topological profile. -/
theorem existsRow358 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (795695
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittTPDRudinBernstein.Space), inferInstance, realises358⟩
-- 100000000010000000000000000100: product(kirch-space, uniform-cone(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness447 : (T0Space ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T1Space ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace)
    × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.KirchSpace)
    × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace)
    × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(ParacompactSpace ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) := ⟨fact928, fact930,
    fact932, fact933, fact934, fact935, fact936, fact937, fact938, fact939, fact940, fact941,
    fact942, fact943, fact944, fact945, fact946, fact947, fact948, fact949, fact950, fact951,
    fact952, fact953, fact954, fact955, fact956, fact957, fact958, fact959⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises447 : Core.studyRow ((TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) = (fun i ↦ (134218753 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218753 (dec_true fact928) (dec_false fact930) (dec_false fact932) (dec_false
    fact933) (dec_false fact934) (dec_false fact935) (dec_false fact936) (dec_false fact937)
    (dec_false fact938) (dec_false fact939) (dec_true fact940) (dec_false fact941) (dec_false
    fact942) (dec_false fact943) (dec_false fact944) (dec_false fact945) (dec_false fact946)
    (dec_false fact947) (dec_false fact948) (dec_false fact949) (dec_false fact950) (dec_false
    fact951) (dec_false fact952) (dec_false fact953) (dec_false fact954) (dec_false fact955)
    (dec_false fact956) (dec_true fact957) (dec_false fact958) (dec_false fact959)

/-- Existence of the indicated topological profile. -/
theorem existsRow447 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218753 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))), inferInstance, realises447⟩
-- 110000000011000000000000000100: wedge(warsaw-circle, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness469 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)))) := ⟨fact960, fact961, fact962, fact963, fact964,
    fact965, fact966, fact967, fact968, fact969, fact970, fact971, fact972, fact973, fact974,
    fact975, fact976, fact977, fact978, fact979, fact980, fact981, fact982, fact983, fact984,
    fact985, fact986, fact988, fact989, fact990⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises469 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)) = (fun i ↦ (134220803 :
    Nat).testBit i.val) :=
  Core.mk_realises 134220803 (dec_true fact960) (dec_true fact961) (dec_false fact962) (dec_false
    fact963) (dec_false fact964) (dec_false fact965) (dec_false fact966) (dec_false fact967)
    (dec_false fact968) (dec_false fact969) (dec_true fact970) (dec_true fact971) (dec_false
    fact972) (dec_false fact973) (dec_false fact974) (dec_false fact975) (dec_false fact976)
    (dec_false fact977) (dec_false fact978) (dec_false fact979) (dec_false fact980) (dec_false
    fact981) (dec_false fact982) (dec_false fact983) (dec_false fact984) (dec_false fact985)
    (dec_false fact986) (dec_true fact988) (dec_false fact989) (dec_false fact990)

/-- Existence of the indicated topological profile. -/
theorem existsRow469 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220803 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittTelophase)), inferInstance, realises469⟩
-- 100000010011000000000000000100: wedge(integer-broom, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness473 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)))) := ⟨fact991, fact992, fact993,
    fact994, fact995, fact996, fact997, fact998, fact999, fact1000, fact1001, fact1002, fact1003,
    fact1004, fact1005, fact1006, fact1008, fact1009, fact1010, fact1011, fact1012, fact1013,
    fact1014, fact1015, fact1016, fact1017, fact1018, fact1019, fact1020, fact1021⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises473 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)) = (fun i ↦ (134220929 :
    Nat).testBit i.val) :=
  Core.mk_realises 134220929 (dec_true fact991) (dec_false fact992) (dec_false fact993) (dec_false
    fact994) (dec_false fact995) (dec_false fact996) (dec_false fact997) (dec_true fact998)
    (dec_false fact999) (dec_false fact1000) (dec_true fact1001) (dec_true fact1002) (dec_false
    fact1003) (dec_false fact1004) (dec_false fact1005) (dec_false fact1006) (dec_false fact1008)
    (dec_false fact1009) (dec_false fact1010) (dec_false fact1011) (dec_false fact1012) (dec_false
    fact1013) (dec_false fact1014) (dec_false fact1015) (dec_false fact1016) (dec_false fact1017)
    (dec_false fact1018) (dec_true fact1019) (dec_false fact1020) (dec_false fact1021)

/-- Existence of the indicated topological profile. -/
theorem existsRow473 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220929 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.LongLine)), inferInstance, realises473⟩
-- 110000000011010000000000000100: wedge(long-circle, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness544 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)))) := ⟨fact1022, fact1023,
    fact1024, fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031, fact1032,
    fact1033, fact1034, fact1035, fact1036, fact1037, fact1038, fact1039, fact1040, fact1041,
    fact1042, fact1043, fact1044, fact1045, fact1046, fact1047, fact1048, fact1049, fact1050,
    fact1051⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises544 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)) = (fun i ↦ (134228995 :
    Nat).testBit i.val) :=
  Core.mk_realises 134228995 (dec_true fact1022) (dec_true fact1023) (dec_false fact1024)
    (dec_false fact1025) (dec_false fact1026) (dec_false fact1027) (dec_false fact1028) (dec_false
    fact1029) (dec_false fact1030) (dec_false fact1031) (dec_true fact1032) (dec_true fact1033)
    (dec_false fact1034) (dec_true fact1035) (dec_false fact1036) (dec_false fact1037) (dec_false
    fact1038) (dec_false fact1039) (dec_false fact1040) (dec_false fact1041) (dec_false fact1042)
    (dec_false fact1043) (dec_false fact1044) (dec_false fact1045) (dec_false fact1046) (dec_false
    fact1047) (dec_false fact1048) (dec_true fact1049) (dec_false fact1050) (dec_false fact1051)

/-- Existence of the indicated topological profile. -/
theorem existsRow544 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134228995 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.HewittTelophase)), inferInstance, realises544⟩
-- 000001000000011000000000000100: sum(hewitt-star-indiscrete-loop, hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness578 : (¬(T0Space ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T1Space
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(T2Space ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittStarIndiscreteLoop)
    ⊕ (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (RegularSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop)))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop)))
    ∧ (LocallyPathConnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittStarIndiscreteLoop)
    ⊕ (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop)))
    ∧ (¬(CompactSpace ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop))))
    := ⟨fact1052, fact1053, fact1054, fact1055, fact1057, fact1058, fact1061, fact1065, fact1067,
    fact1069, fact1071, fact1072, fact1073, fact1074, fact1075, fact1076, fact1077, fact1078,
    fact1079, fact1082, fact1084, fact1086, fact1088, fact1091, fact1092, fact1094, fact1096,
    fact1098, fact1101, fact1103⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises578 : Core.studyRow ((TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)) = (fun i ↦ (134242336 : Nat).testBit i.val) :=
  Core.mk_realises 134242336 (dec_false fact1052) (dec_false fact1053) (dec_false fact1054)
    (dec_false fact1055) (dec_false fact1057) (dec_true fact1058) (dec_false fact1061) (dec_false
    fact1065) (dec_false fact1067) (dec_false fact1069) (dec_false fact1071) (dec_false fact1072)
    (dec_false fact1073) (dec_true fact1074) (dec_true fact1075) (dec_false fact1076) (dec_false
    fact1077) (dec_false fact1078) (dec_false fact1079) (dec_false fact1082) (dec_false fact1084)
    (dec_false fact1086) (dec_false fact1088) (dec_false fact1091) (dec_false fact1092) (dec_false
    fact1094) (dec_false fact1096) (dec_true fact1098) (dec_false fact1101) (dec_false fact1103)

/-- Existence of the indicated topological profile. -/
theorem existsRow578 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242336 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittStarIndiscreteLoop) ⊕ (TopologyByExample.HewittStarIndiscreteLoop)),
    inferInstance, realises578⟩
-- 000001000011011000000000000100: indiscrete-loop-blowup(hewitt-star-indiscrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness590 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)))) :=
    ⟨fact1104, fact1105, fact1108, fact1109, fact1110, fact1111, fact1112, fact1113, fact1114,
    fact1115, fact1116, fact1106, fact1107, fact1117, fact1118, fact1119, fact1120, fact1121,
    fact1122, fact1123, fact1124, fact1125, fact1126, fact1127, fact1129, fact1130, fact1131,
    fact1133, fact1134, fact1135⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises590 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)) = (fun i ↦ (134245408 : Nat).testBit i.val) :=
  Core.mk_realises 134245408 (dec_false fact1104) (dec_false fact1105) (dec_false fact1108)
    (dec_false fact1109) (dec_false fact1110) (dec_true fact1111) (dec_false fact1112) (dec_false
    fact1113) (dec_false fact1114) (dec_false fact1115) (dec_true fact1116) (dec_true fact1106)
    (dec_false fact1107) (dec_true fact1117) (dec_true fact1118) (dec_false fact1119) (dec_false
    fact1120) (dec_false fact1121) (dec_false fact1122) (dec_false fact1123) (dec_false fact1124)
    (dec_false fact1125) (dec_false fact1126) (dec_false fact1127) (dec_false fact1129) (dec_false
    fact1130) (dec_false fact1131) (dec_true fact1133) (dec_false fact1134) (dec_false fact1135)

/-- Existence of the indicated topological profile. -/
theorem existsRow590 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245408 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteTail)),
    inferInstance, realises590⟩
-- 110000000011111000000000000100: wedge(unit-interval, hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness601 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact1136, fact1137, fact1138, fact1139,
    fact1140, fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148,
    fact1149, fact1150, fact1151, fact1152, fact1153, fact1154, fact1155, fact1156, fact1157,
    fact1158, fact1159, fact1160, fact1161, fact1162, fact1163, fact1164, fact1165⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises601 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)) = (fun i ↦ (134249475 : Nat).testBit i.val) :=
  Core.mk_realises 134249475 (dec_true fact1136) (dec_true fact1137) (dec_false fact1138)
    (dec_false fact1139) (dec_false fact1140) (dec_false fact1141) (dec_false fact1142) (dec_false
    fact1143) (dec_false fact1144) (dec_false fact1145) (dec_true fact1146) (dec_true fact1147)
    (dec_true fact1148) (dec_true fact1149) (dec_true fact1150) (dec_false fact1151) (dec_false
    fact1152) (dec_false fact1153) (dec_false fact1154) (dec_false fact1155) (dec_false fact1156)
    (dec_false fact1157) (dec_false fact1158) (dec_false fact1159) (dec_false fact1160) (dec_false
    fact1161) (dec_false fact1162) (dec_true fact1163) (dec_false fact1164) (dec_false fact1165)

/-- Existence of the indicated topological profile. -/
theorem existsRow601 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249475 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.HewittStarDoubledCircle)),
    inferInstance, realises601⟩
-- 000001000011111000000000000100: indiscrete-loop-blowup(hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness602 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)))) :=
    ⟨fact1166, fact1167, fact1170, fact1171, fact1172, fact1173, fact1174, fact1175, fact1176,
    fact1177, fact1178, fact1179, fact1180, fact1181, fact1168, fact1169, fact1182, fact1183,
    fact1184, fact1185, fact1186, fact1187, fact1188, fact1189, fact1191, fact1192, fact1193,
    fact1194, fact1195, fact1196⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises602 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)) = (fun i ↦ (134249504 : Nat).testBit i.val) :=
  Core.mk_realises 134249504 (dec_false fact1166) (dec_false fact1167) (dec_false fact1170)
    (dec_false fact1171) (dec_false fact1172) (dec_true fact1173) (dec_false fact1174) (dec_false
    fact1175) (dec_false fact1176) (dec_false fact1177) (dec_true fact1178) (dec_true fact1179)
    (dec_true fact1180) (dec_true fact1181) (dec_true fact1168) (dec_false fact1169) (dec_false
    fact1182) (dec_false fact1183) (dec_false fact1184) (dec_false fact1185) (dec_false fact1186)
    (dec_false fact1187) (dec_false fact1188) (dec_false fact1189) (dec_false fact1191) (dec_false
    fact1192) (dec_false fact1193) (dec_true fact1194) (dec_false fact1195) (dec_false fact1196)

/-- Existence of the indicated topological profile. -/
theorem existsRow602 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249504 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittStarIndiscreteLoop)),
    inferInstance, realises602⟩
-- 110000000000011100000000000100: sum(hewitt-telophase, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness613 : (T0Space ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase))) ∧ (T1Space ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(T25Space ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase))) ∧ (¬(CompactSpace ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)))) := ⟨fact1197,
    fact1198, fact1199, fact1200, fact1201, fact1202, fact1203, fact1204, fact1205, fact1206,
    fact1208, fact1209, fact1210, fact1211, fact1212, fact1213, fact1214, fact1216, fact1217,
    fact1215, fact1218, fact1219, fact1220, fact1221, fact1222, fact1223, fact1224, fact1225,
    fact1226, fact1227⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises613 : Core.studyRow ((TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)) = (fun i ↦ (134275075 : Nat).testBit i.val) :=
  Core.mk_realises 134275075 (dec_true fact1197) (dec_true fact1198) (dec_false fact1199)
    (dec_false fact1200) (dec_false fact1201) (dec_false fact1202) (dec_false fact1203) (dec_false
    fact1204) (dec_false fact1205) (dec_false fact1206) (dec_false fact1208) (dec_false fact1209)
    (dec_false fact1210) (dec_true fact1211) (dec_true fact1212) (dec_true fact1213) (dec_false
    fact1214) (dec_false fact1216) (dec_false fact1217) (dec_false fact1215) (dec_false fact1218)
    (dec_false fact1219) (dec_false fact1220) (dec_false fact1221) (dec_false fact1222) (dec_false
    fact1223) (dec_false fact1224) (dec_true fact1225) (dec_false fact1226) (dec_false fact1227)

/-- Existence of the indicated topological profile. -/
theorem existsRow613 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275075 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittTelophase) ⊕ (TopologyByExample.HewittTelophase)), inferInstance,
    realises613⟩
-- 000001111000011100000000000100: sum(indiscrete-reals, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness628 : (¬(T0Space ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(T1Space ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(T2Space ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(T25Space ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (RegularSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (NormalSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(PreconnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology (ℝ)
    ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology (ℝ)
    ⊤) ⊕ (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology (ℝ)
    ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) := ⟨Shared02.fact1152, Shared02.fact1154, Shared02.fact1156,
    Shared02.fact1158, Shared02.fact1141, Shared02.fact1150, Shared02.fact1137, Shared02.fact1148,
    Shared02.fact1134, fact1228, fact1230, fact1231, fact1232, Shared02.fact1144,
    Shared02.fact1145, Shared02.fact1142, fact1233, fact1234, fact1235, fact1236, fact1237,
    fact1238, fact1239, fact1240, fact1241, fact1242, fact1243, fact1244, fact1245, fact1246⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises628 : Core.studyRow ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)) = (fun i
    ↦ (134275552 : Nat).testBit i.val) :=
  Core.mk_realises 134275552 (dec_false Shared02.fact1152) (dec_false Shared02.fact1154) (dec_false
    Shared02.fact1156) (dec_false Shared02.fact1158) (dec_false Shared02.fact1141) (dec_true
    Shared02.fact1150) (dec_true Shared02.fact1137) (dec_true Shared02.fact1148) (dec_true
    Shared02.fact1134) (dec_false fact1228) (dec_false fact1230) (dec_false fact1231) (dec_false
    fact1232) (dec_true Shared02.fact1144) (dec_true Shared02.fact1145) (dec_true
    Shared02.fact1142) (dec_false fact1233) (dec_false fact1234) (dec_false fact1235) (dec_false
    fact1236) (dec_false fact1237) (dec_false fact1238) (dec_false fact1239) (dec_false fact1240)
    (dec_false fact1241) (dec_false fact1242) (dec_false fact1243) (dec_true fact1244) (dec_false
    fact1245) (dec_false fact1246)

/-- Existence of the indicated topological profile. -/
theorem existsRow628 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275552 : Nat).testBit i.val) :=
  ⟨((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)), inferInstance, realises628⟩
-- 000000000011111100000000000100: uniform-cone(interlocking-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness635 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)))) := ⟨fact1247,
    fact1248, fact1250, fact1252, fact1254, fact1258, fact1259, fact1260, fact1261, fact1263,
    fact1265, fact1264, fact1266, fact1267, fact1268, fact1269, fact1271, fact1272, fact1273,
    fact1274, fact1275, fact1276, fact1277, fact1278, fact1281, fact1280, fact1285, fact1286,
    fact1287, fact1288⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises635 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)) = (fun i ↦ (134282240 : Nat).testBit i.val) :=
  Core.mk_realises 134282240 (dec_false fact1247) (dec_false fact1248) (dec_false fact1250)
    (dec_false fact1252) (dec_false fact1254) (dec_false fact1258) (dec_false fact1259) (dec_false
    fact1260) (dec_false fact1261) (dec_false fact1263) (dec_true fact1265) (dec_true fact1264)
    (dec_true fact1266) (dec_true fact1267) (dec_true fact1268) (dec_true fact1269) (dec_false
    fact1271) (dec_false fact1272) (dec_false fact1273) (dec_false fact1274) (dec_false fact1275)
    (dec_false fact1276) (dec_false fact1277) (dec_false fact1278) (dec_false fact1281) (dec_false
    fact1280) (dec_false fact1285) (dec_true fact1286) (dec_false fact1287) (dec_false fact1288)

/-- Existence of the indicated topological profile. -/
theorem existsRow635 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282240 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.InterlockingInterval)), inferInstance,
    realises635⟩
-- 110000000011111100000000000100: uniform-cone(hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness637 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))
    ∧ (T1Space (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))))
    ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))
    ∧ (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)))) := ⟨fact1289, fact1290,
    fact1291, fact1292, fact1293, fact1294, fact1295, fact1296, fact1297, fact1298, fact1300,
    fact1299, fact1301, fact1302, fact1303, fact1304, fact1305, fact1306, fact1307, fact1310,
    fact1311, fact1312, fact1313, fact1314, fact1309, fact1308, fact1315, fact1316, fact1317,
    fact1318⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises637 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)) = (fun i ↦ (134282243 : Nat).testBit i.val) :=
  Core.mk_realises 134282243 (dec_true fact1289) (dec_true fact1290) (dec_false fact1291)
    (dec_false fact1292) (dec_false fact1293) (dec_false fact1294) (dec_false fact1295) (dec_false
    fact1296) (dec_false fact1297) (dec_false fact1298) (dec_true fact1300) (dec_true fact1299)
    (dec_true fact1301) (dec_true fact1302) (dec_true fact1303) (dec_true fact1304) (dec_false
    fact1305) (dec_false fact1306) (dec_false fact1307) (dec_false fact1310) (dec_false fact1311)
    (dec_false fact1312) (dec_false fact1313) (dec_false fact1314) (dec_false fact1309) (dec_false
    fact1308) (dec_false fact1315) (dec_true fact1316) (dec_false fact1317) (dec_false fact1318)

/-- Existence of the indicated topological profile. -/
theorem existsRow637 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282243 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittTelophase)), inferInstance, realises637⟩
-- 100000000010000000100000000100: product(integer-broom, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness660 : (T0Space ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))
    ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧ (¬(T2Space
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)))) := ⟨fact1319, fact1321,
    fact1322, fact1323, fact1324, fact1325, fact1326, fact1327, fact1328, fact1329, fact1330,
    fact1331, fact1332, fact1333, fact1334, fact1335, fact1336, fact1337, fact1338, fact1339,
    fact1340, fact1341, fact1342, fact1343, fact1344, fact1345, fact1346, fact1347, fact1348,
    fact1349⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises660 : Core.studyRow ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)) = (fun i ↦ (134480897 : Nat).testBit i.val) :=
  Core.mk_realises 134480897 (dec_true fact1319) (dec_false fact1321) (dec_false fact1322)
    (dec_false fact1323) (dec_false fact1324) (dec_false fact1325) (dec_false fact1326) (dec_false
    fact1327) (dec_false fact1328) (dec_false fact1329) (dec_true fact1330) (dec_false fact1331)
    (dec_false fact1332) (dec_false fact1333) (dec_false fact1334) (dec_false fact1335) (dec_false
    fact1336) (dec_false fact1337) (dec_true fact1338) (dec_false fact1339) (dec_false fact1340)
    (dec_false fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false fact1344) (dec_false
    fact1345) (dec_false fact1346) (dec_true fact1347) (dec_false fact1348) (dec_false fact1349)

/-- Existence of the indicated topological profile. -/
theorem existsRow660 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480897 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (TopologyByExample.KirchSpace)), inferInstance, realises660⟩
-- 000000000011000000100000000100: wedge(integer-broom, hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness666 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)))) := ⟨fact1350, fact1351, fact1352, fact1353,
    fact1354, fact1355, fact1356, fact1357, fact1358, fact1359, fact1360, fact1361, fact1362,
    fact1363, fact1364, fact1365, fact1366, fact1367, fact1368, fact1369, fact1370, fact1371,
    fact1372, fact1373, fact1374, fact1375, fact1376, fact1377, fact1378, fact1379⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises666 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)) = (fun i ↦
    (134482944 : Nat).testBit i.val) :=
  Core.mk_realises 134482944 (dec_false fact1350) (dec_false fact1351) (dec_false fact1352)
    (dec_false fact1353) (dec_false fact1354) (dec_false fact1355) (dec_false fact1356) (dec_false
    fact1357) (dec_false fact1358) (dec_false fact1359) (dec_true fact1360) (dec_true fact1361)
    (dec_false fact1362) (dec_false fact1363) (dec_false fact1364) (dec_false fact1365) (dec_false
    fact1366) (dec_false fact1367) (dec_true fact1368) (dec_false fact1369) (dec_false fact1370)
    (dec_false fact1371) (dec_false fact1372) (dec_false fact1373) (dec_false fact1374) (dec_false
    fact1375) (dec_false fact1376) (dec_true fact1377) (dec_false fact1378) (dec_false fact1379)

/-- Existence of the indicated topological profile. -/
theorem existsRow666 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134482944 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.HewittStarIndiscreteLoop)), inferInstance, realises666⟩
-- 100000000011000000100000000100: wedge(integer-broom, closed-extension(long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness667 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) := ⟨fact1380, fact1381, fact1382, fact1383, fact1384,
    fact1385, fact1386, fact1387, fact1388, fact1389, fact1390, fact1391, fact1392, fact1393,
    fact1394, fact1395, fact1399, fact1398, fact1400, fact1401, fact1402, fact1403, fact1404,
    fact1405, fact1406, fact1407, fact1408, fact1409, fact1410, fact1411⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises667 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))) = (fun i ↦ (134482945 : Nat).testBit i.val) :=
  Core.mk_realises 134482945 (dec_true fact1380) (dec_false fact1381) (dec_false fact1382)
    (dec_false fact1383) (dec_false fact1384) (dec_false fact1385) (dec_false fact1386) (dec_false
    fact1387) (dec_false fact1388) (dec_false fact1389) (dec_true fact1390) (dec_true fact1391)
    (dec_false fact1392) (dec_false fact1393) (dec_false fact1394) (dec_false fact1395) (dec_false
    fact1399) (dec_false fact1398) (dec_true fact1400) (dec_false fact1401) (dec_false fact1402)
    (dec_false fact1403) (dec_false fact1404) (dec_false fact1405) (dec_false fact1406) (dec_false
    fact1407) (dec_false fact1408) (dec_true fact1409) (dec_false fact1410) (dec_false fact1411)

/-- Existence of the indicated topological profile. -/
theorem existsRow667 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134482945 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))), inferInstance, realises667⟩
-- 110000000011000000100000000100: wedge(hewitt-condensed-comb, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness668 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)))) := ⟨fact1412, fact1413, fact1414, fact1415, fact1416,
    fact1417, fact1418, fact1419, fact1420, fact1421, fact1422, fact1423, fact1424, fact1425,
    fact1426, fact1427, fact1428, fact1429, fact1430, fact1431, fact1432, fact1433, fact1434,
    fact1435, fact1436, fact1437, fact1438, fact1439, fact1440, fact1441⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises668 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)) = (fun i ↦
    (134482947 : Nat).testBit i.val) :=
  Core.mk_realises 134482947 (dec_true fact1412) (dec_true fact1413) (dec_false fact1414)
    (dec_false fact1415) (dec_false fact1416) (dec_false fact1417) (dec_false fact1418) (dec_false
    fact1419) (dec_false fact1420) (dec_false fact1421) (dec_true fact1422) (dec_true fact1423)
    (dec_false fact1424) (dec_false fact1425) (dec_false fact1426) (dec_false fact1427) (dec_false
    fact1428) (dec_false fact1429) (dec_true fact1430) (dec_false fact1431) (dec_false fact1432)
    (dec_false fact1433) (dec_false fact1434) (dec_false fact1435) (dec_false fact1436) (dec_false
    fact1437) (dec_false fact1438) (dec_true fact1439) (dec_false fact1440) (dec_false fact1441)

/-- Existence of the indicated topological profile. -/
theorem existsRow668 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134482947 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittTelophase)), inferInstance, realises668⟩
-- 000001000011000000100000000100: wedge(hewitt-condensed-comb, hewitt-star-indiscrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness669 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)))) := ⟨fact1442, fact1443, fact1444, fact1445,
    fact1446, fact1447, fact1448, fact1449, fact1450, fact1451, fact1452, fact1453, fact1454,
    fact1455, fact1456, fact1457, fact1458, fact1459, fact1460, fact1461, fact1462, fact1463,
    fact1464, fact1465, fact1466, fact1467, fact1468, fact1469, fact1470, fact1471⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises669 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)) = (fun i
    ↦ (134482976 : Nat).testBit i.val) :=
  Core.mk_realises 134482976 (dec_false fact1442) (dec_false fact1443) (dec_false fact1444)
    (dec_false fact1445) (dec_false fact1446) (dec_true fact1447) (dec_false fact1448) (dec_false
    fact1449) (dec_false fact1450) (dec_false fact1451) (dec_true fact1452) (dec_true fact1453)
    (dec_false fact1454) (dec_false fact1455) (dec_false fact1456) (dec_false fact1457) (dec_false
    fact1458) (dec_false fact1459) (dec_true fact1460) (dec_false fact1461) (dec_false fact1462)
    (dec_false fact1463) (dec_false fact1464) (dec_false fact1465) (dec_false fact1466) (dec_false
    fact1467) (dec_false fact1468) (dec_true fact1469) (dec_false fact1470) (dec_false fact1471)

/-- Existence of the indicated topological profile. -/
theorem existsRow669 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134482976 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittStarIndiscreteTail)), inferInstance, realises669⟩
-- 000000000011010000100000000100: wedge( hewitt-star-indiscrete-tail,
--   opc-hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness692 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) := ⟨fact1472, fact1473, fact1474,
    fact1475, fact1476, fact1477, fact1478, fact1479, fact1480, fact1481, fact1482, fact1483,
    fact1484, fact1485, fact1486, fact1487, fact1494, fact1495, fact1496, fact1497, fact1498,
    fact1499, fact1500, fact1501, fact1502, fact1503, fact1504, fact1505, fact1506, fact1507⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises692 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) = (fun i ↦ (134491136 : Nat).testBit
    i.val) :=
  Core.mk_realises 134491136 (dec_false fact1472) (dec_false fact1473) (dec_false fact1474)
    (dec_false fact1475) (dec_false fact1476) (dec_false fact1477) (dec_false fact1478) (dec_false
    fact1479) (dec_false fact1480) (dec_false fact1481) (dec_true fact1482) (dec_true fact1483)
    (dec_false fact1484) (dec_true fact1485) (dec_false fact1486) (dec_false fact1487) (dec_false
    fact1494) (dec_false fact1495) (dec_true fact1496) (dec_false fact1497) (dec_false fact1498)
    (dec_false fact1499) (dec_false fact1500) (dec_false fact1501) (dec_false fact1502) (dec_false
    fact1503) (dec_false fact1504) (dec_true fact1505) (dec_false fact1506) (dec_false fact1507)

/-- Existence of the indicated topological profile. -/
theorem existsRow692 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491136 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)), inferInstance, realises692⟩
-- 110000000011010000100000000100: wedge(hewitt-condensed-bernstein-cone, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness694 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)))) :=
    ⟨fact1508, fact1509, fact1510, fact1511, fact1512, fact1513, fact1514, fact1515, fact1516,
    fact1517, fact1518, fact1519, fact1520, fact1521, fact1522, fact1523, fact1524, fact1525,
    fact1526, fact1527, fact1528, fact1529, fact1530, fact1531, fact1532, fact1533, fact1534,
    fact1535, fact1536, fact1537⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises694 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)) = (fun i
    ↦ (134491139 : Nat).testBit i.val) :=
  Core.mk_realises 134491139 (dec_true fact1508) (dec_true fact1509) (dec_false fact1510)
    (dec_false fact1511) (dec_false fact1512) (dec_false fact1513) (dec_false fact1514) (dec_false
    fact1515) (dec_false fact1516) (dec_false fact1517) (dec_true fact1518) (dec_true fact1519)
    (dec_false fact1520) (dec_true fact1521) (dec_false fact1522) (dec_false fact1523) (dec_false
    fact1524) (dec_false fact1525) (dec_true fact1526) (dec_false fact1527) (dec_false fact1528)
    (dec_false fact1529) (dec_false fact1530) (dec_false fact1531) (dec_false fact1532) (dec_false
    fact1533) (dec_false fact1534) (dec_true fact1535) (dec_false fact1536) (dec_false fact1537)

/-- Existence of the indicated topological profile. -/
theorem existsRow694 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491139 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittTelophase)), inferInstance, realises694⟩
-- 000001000011010000100000000100: wedge( hewitt-condensed-bernstein-cone,
--   hewitt-star-indiscrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness695 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)))) := ⟨fact1538, fact1539, fact1540, fact1541,
    fact1542, fact1543, fact1544, fact1545, fact1546, fact1547, fact1548, fact1549, fact1550,
    fact1551, fact1552, fact1553, fact1554, fact1555, fact1556, fact1557, fact1558, fact1559,
    fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06
