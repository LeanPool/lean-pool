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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact2223 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact125 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic12 _ _ _ fact2214 fact2230 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h4840 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h4841 : Nonempty (CofiniteTopology ℝ) := condition483
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact124 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact126 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact127 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact123 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℝ))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(DiscreteTopology (sp73)) :=
  propLogic179 _ _ Shared01.fact111 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℝ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact91 («conditional_rule.sum-metrizable» (X := (CofiniteTopology ℝ))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic179 _ _ Shared01.fact92 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic178 _ _ Shared01.fact110 Shared01.fact110 («conditional_rule.sum-countably-metacompact»
    (X := (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : CompactSpace (sp73) :=
  propLogic178 _ _ Shared01.fact89 Shared01.fact89 («conditional_rule.sum-compact» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ParacompactSpace (sp73) :=
  propLogic178 _ _ Shared01.fact119 Shared01.fact119 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℝ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(T0Space (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(T1Space (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(T2Space (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(T25Space (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : RegularSpace (sp56) :=
  propLogic138 _ _ _ fact906 Shared02.fact1149 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : CompletelyRegularSpace (sp56) :=
  propLogic138 _ _ _ fact910 Shared02.fact1136 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : NormalSpace (sp56) :=
  propLogic138 _ _ _ fact914 Shared02.fact1147 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : CompletelyNormalSpace (sp56) :=
  propLogic138 _ _ _ fact913 Shared02.fact1133 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic100 _ _ _ fact919 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(PreconnectedSpace (sp56)) :=
  have _h4884 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4885 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h4888 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4889 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2254 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : LocallyConnectedSpace (sp56) :=
  propLogic138 _ _ _ fact926 Shared02.fact1143 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : LocallyPathConnectedSpace (sp56) :=
  propLogic138 _ _ _ fact895 Shared02.fact874 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : TopologyByExample.LocallyArcConnectedSpace (sp56) :=
  propLogic138 _ _ _ fact894 Shared02.fact873 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact2253 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic8 _ _ _ fact2256 fact2254 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h4904 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4905 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic100 _ _ _ fact1120 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic100 _ _ _ fact1122 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic100 _ _ _ fact1124 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic100 _ _ _ fact1126 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic100 _ _ _ fact1128 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(DiscreteTopology (sp56)) :=
  propLogic100 _ _ _ fact1119 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic100 _ _ _ fact1118 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic100 _ _ _ fact1132 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic138 _ _ _ fact952 Shared00.fact442 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : CompactSpace (sp56) :=
  propLogic138 _ _ _ fact904 Shared00.fact428 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ParacompactSpace (sp56) :=
  propLogic138 _ _ _ fact956 Shared00.fact451 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : T0Space (sp34) :=
  propLogic178 _ _ fact1137 fact1137 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : T1Space (sp34) :=
  propLogic178 _ _ fact887 fact887 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : T2Space (sp34) :=
  propLogic178 _ _ fact886 fact886 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : T25Space (sp34) :=
  propLogic178 _ _ fact1141 fact1141 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : TopologyByExample.FunctionallyHausdorffSpace (sp34) :=
  propLogic178 _ _ fact1143 fact1143 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : RegularSpace (sp34) :=
  propLogic178 _ _ fact906 fact906 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : CompletelyRegularSpace (sp34) :=
  propLogic178 _ _ fact910 fact910 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : NormalSpace (sp34) :=
  propLogic178 _ _ fact914 fact914 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : CompletelyNormalSpace (sp34) :=
  propLogic178 _ _ fact913 fact913 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic179 _ _ fact919 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(PreconnectedSpace (sp34)) :=
  have _h4950 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4951 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h4954 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4955 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact2284 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : LocallyConnectedSpace (sp34) :=
  propLogic178 _ _ fact926 fact926 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : LocallyPathConnectedSpace (sp34) :=
  propLogic178 _ _ fact895 fact895 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : TopologyByExample.LocallyArcConnectedSpace (sp34) :=
  propLogic178 _ _ fact894 fact894 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact2283 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic179 _ _ fact1120 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic12 _ _ _ fact2274 fact2290 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h4972 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4973 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic179 _ _ fact1122 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic179 _ _ fact1124 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic179 _ _ fact1126 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic179 _ _ fact1128 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(DiscreteTopology (sp34)) :=
  propLogic179 _ _ fact1119 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic179 _ _ fact1118 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic179 _ _ fact1132 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic178 _ _ fact952 fact952 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : CompactSpace (sp34) :=
  propLogic178 _ _ fact904 fact904 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ParacompactSpace (sp34) :=
  propLogic178 _ _ fact956 fact956 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(T0Space (sp53)) :=
  have _h4996 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h4997 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(T1Space (sp53)) :=
  have _h5000 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5001 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T2Space (sp53)) :=
  have _h5004 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5005 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(T25Space (sp53)) :=
  have _h5008 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5009 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  have _h5012 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5013 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : RegularSpace (sp53) :=
  propLogic5 _ _ _ fact906 Shared03.fact704 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : CompletelyRegularSpace (sp53) :=
  propLogic5 _ _ _ fact910 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : NormalSpace (sp53) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact914 fact951 Shared03.fact689 Shared03.fact704
    Shared03.fact825 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : CompletelyNormalSpace (sp53) :=
  have _h5022 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic43 _ _ _ Shared03.fact596 fact913
    («conditional_rule.product-indiscrete-completely-normal» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(PerfectlyNormalSpace (sp53)) :=
  have _h5025 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact919 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : PreconnectedSpace (sp53) :=
  propLogic5 _ _ _ fact980 Shared03.fact615 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : TopologyByExample.PathPreconnectedSpace (sp53) :=
  propLogic5 _ _ _ fact963 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : TopologyByExample.ArcConnectedSpace (sp53) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact962 fact1120
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : LocallyConnectedSpace (sp53) :=
  propLogic5 _ _ _ fact926 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : LocallyPathConnectedSpace (sp53) :=
  propLogic5 _ _ _ fact895 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : TopologyByExample.LocallyArcConnectedSpace (sp53) :=
  have _h5038 : Nontrivial TopologyByExample.CompactUncountableStar := condition1275
  propLogic131 _ _ _ _ fact962 fact894 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

private theorem fact2319 : ¬(Subsingleton TopologyByExample.CompactUncountableStar) :=
  propLogic1 _ _ fact1254 (fun _ ↦ «conditional_rule.subsingleton-implies-indiscrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic167 _ _ _ fact2319 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact2320 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h5047 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5048 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1255 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  have _h5051 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5052 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1120 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TotallyDisconnectedSpace (sp53)) :=
  have _h5055 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5056 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1122 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TotallySeparatedSpace (sp53)) :=
  have _h5059 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5060 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1124 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(ZeroDimensionalSpace (sp53)) :=
  have _h5063 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5064 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1126 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  have _h5067 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5068 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1128 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(DiscreteTopology (sp53)) :=
  have _h5071 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ fact1119 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  have _h5074 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5075 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1118 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  have _h5078 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  have _h5079 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ fact1132 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic99 _ _ _ _ _ fact904 Shared03.fact1180
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : CompactSpace (sp53) :=
  propLogic5 _ _ _ fact904 Shared03.fact689 (fun _ _ ↦ «conditional_rule.product-compact.forward»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ParacompactSpace (sp53) :=
  propLogic101 _ _ _ fact904 Shared01.fact428 («conditional_rule.product-compact-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUncountableStar) :=
  propLogic38 _ _ _ fact894 fact1119 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUncountableStar) :=
  propLogic1 _ _ fact2334 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : T1Space TopologyByExample.CompactDispersionCantor :=
    TopologyByExample.CompactDispersionCantor.t1Space

private theorem condition2337 : Nonempty TopologyByExample.CompactDispersionCantor := by
  have h5093 : Nonempty TopologyByExample.CompactDispersionCantor := inferInstance
  exact h5093

private theorem fact2338 : TopologyByExample.HasClosedPoint
    TopologyByExample.CompactDispersionCantor :=
  have _h5094 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic3 _ _ fact2336 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : T0Space TopologyByExample.CompactDispersionCantor :=
  propLogic3 _ _ fact2336 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : T0Space (sp37) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1003 fact2339
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(T1Space (sp37)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : CompactSpace TopologyByExample.CompactDispersionCantor :=
    TopologyByExample.CompactDispersionCantor.compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactDispersionCantor :=
    TopologyByExample.CompactDispersionCantor.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactDispersionCantor :=
  propLogic3 _ _ fact2343 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactDispersionCantor) :=
    TopologyByExample.CompactDispersionCantor.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(NormalSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic200 _ _ _ _ fact2342 fact2344 fact2345 (fun _ _ _ ↦
    «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(T2Space TopologyByExample.CompactDispersionCantor) :=
  propLogic9 _ _ _ fact2342 fact2346 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(T2Space (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2347 («conditional_rule.wedge-t2» (X :=
    (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(T25Space TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2347 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(T25Space (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2349 («conditional_rule.wedge-urysohn» (X
    := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2349 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2351
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

private theorem fact2353 : SigmaCompactSpace TopologyByExample.CompactDispersionCantor :=
  propLogic4 _ _ fact2342 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.CompactDispersionCantor)))

private theorem fact2354 : LindelofSpace TopologyByExample.CompactDispersionCantor :=
  propLogic3 _ _ fact2353 (fun _ ↦ «conditional_rule.sigma-compact-implies-lindelof» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(RegularSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic48 _ _ _ fact2354 fact2346 (fun _ _ ↦ «conditional_rule.regular-lindelof-implies-normal»
    (X := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(RegularSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2355 («conditional_rule.wedge-regular» (X
    := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(CompletelyRegularSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2355 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2357
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(NormalSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2346 («conditional_rule.wedge-normal» (X :=
    (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(CompletelyNormalSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2346 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2360
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(PerfectlyNormalSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2360 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2362
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : PreconnectedSpace TopologyByExample.CompactDispersionCantor :=
  propLogic4 _ _ fact2344 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : PreconnectedSpace (sp37) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1020 fact2364
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic11 _ _ _ fact2344 fact2345 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2366
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2366 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2368
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(LocallyConnectedSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic11 _ _ _ fact2343 fact2345 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2370
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(LocallyPathConnectedSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2370 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2372
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2372 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2374
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : TopologyByExample.HasDispersionPoint (sp37) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1038 fact2336
    Shared01.fact1022 fact2343 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : TopologyByExample.BiconnectedSpace (sp37) :=
  propLogic3 _ _ fact2376 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2345
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(DiscreteTopology TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2370 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(TotallyDisconnectedSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic9 _ _ _ fact2364 fact2380 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2381
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TotallySeparatedSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2347 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2383
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

private theorem fact2385 : ¬(PreirreducibleSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2345 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.CompactDispersionCantor)))

private theorem fact2386 : ¬(IndiscreteTopology TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2385 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(ZeroDimensionalSpace TopologyByExample.CompactDispersionCantor) :=
  propLogic9 _ _ _ fact2364 fact2386 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2387
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic11 _ _ _ fact2344 fact2345 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2389 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(DiscreteTopology (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2380 («conditional_rule.wedge-discrete» (X
    := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2347 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2338 fact2392 («conditional_rule.wedge-metrizable»
    (X := (Prop)) (Y := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactDispersionCantor) :=
  propLogic0 _ _ fact2392 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2338 fact2394
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

private theorem fact2396 : CountablyCompactSpace TopologyByExample.CompactDispersionCantor :=
  propLogic4 _ _ fact2342 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CompactDispersionCantor)))

private theorem fact2397 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompactDispersionCantor :=
  propLogic4 _ _ fact2396 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactDispersionCantor :=
  propLogic3 _ _ fact2397 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1025 fact2398
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : CompactSpace (sp37) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1012 fact2342
    («conditional_rule.wedge-compact» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ParacompactSpace TopologyByExample.CompactDispersionCantor :=
  propLogic4 _ _ fact2342 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ParacompactSpace (sp37) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2338 Shared01.fact1032 fact2401
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : T0Space (sp60) :=
  propLogic5 _ _ _ Shared02.fact202 Shared02.fact538 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(T1Space (sp60)) :=
  have _h5220 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5221 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(T2Space (sp60)) :=
  have _h5224 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5225 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(T25Space (sp60)) :=
  have _h5228 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5229 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h5232 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5233 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(RegularSpace (sp60)) :=
  have _h5236 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5237 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(CompletelyRegularSpace (sp60)) :=
  have _h5240 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5241 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(NormalSpace (sp60)) :=
  have _h5244 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(CompletelyNormalSpace (sp60)) :=
  have _h5247 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h5250 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared02.fact201 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : PreconnectedSpace (sp60) :=
  propLogic5 _ _ _ Shared02.fact189 Shared02.fact530 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h5255 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5256 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact2414 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(LocallyConnectedSpace (sp60)) :=
  have _h5261 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5262 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(LocallyPathConnectedSpace (sp60)) :=
  have _h5265 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5266 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact2417 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic167 _ _ _ Shared02.fact204 Shared02.fact517
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact2419 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : TopologyByExample.StronglyConnectedSpace (sp60) :=
  propLogic5 _ _ _ Shared02.fact177 Shared02.fact536 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  have _h5277 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5278 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact552 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h5281 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5282 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h5285 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5286 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h5289 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5290 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  have _h5293 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5294 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(DiscreteTopology (sp60)) :=
  have _h5297 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared02.fact192 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h5300 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5301 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h5304 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5305 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic99 _ _ _ _ _ Shared02.fact172 Shared02.fact533
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : CompactSpace (sp60) :=
  propLogic5 _ _ _ Shared02.fact172 Shared02.fact522 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ParacompactSpace (sp60) :=
  propLogic101 _ _ _ Shared02.fact172 Shared02.fact545
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : T0Space (sp61) :=
  propLogic5 _ _ _ Shared01.fact103 Shared02.fact538 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(T1Space (sp61)) :=
  have _h5316 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5317 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact548 («conditional_rule.product-t1» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(T2Space (sp61)) :=
  have _h5320 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5321 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(T25Space (sp61)) :=
  have _h5324 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5325 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  have _h5328 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5329 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(RegularSpace (sp61)) :=
  have _h5332 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5333 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(CompletelyRegularSpace (sp61)) :=
  have _h5336 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5337 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(NormalSpace (sp61)) :=
  have _h5340 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(CompletelyNormalSpace (sp61)) :=
  have _h5343 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(PerfectlyNormalSpace (sp61)) :=
  have _h5346 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : PreconnectedSpace (sp61) :=
  propLogic5 _ _ _ Shared01.fact107 Shared02.fact530 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : TopologyByExample.PathPreconnectedSpace (sp61) :=
  propLogic5 _ _ _ Shared01.fact120 Shared02.fact529 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : TopologyByExample.ArcConnectedSpace (sp61) :=
  propLogic130 _ _ _ _ Shared02.fact528 Shared01.fact87 Shared01.fact125
    («conditional_rule.product-arc-connected-ultraconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(LocallyConnectedSpace (sp61)) :=
  have _h5355 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5356 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact534 («conditional_rule.product-locally-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(LocallyPathConnectedSpace (sp61)) :=
  have _h5359 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5360 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic97 _ _ _ Shared02.fact541 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact2447 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared02.fact517
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact2449 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : TopologyByExample.StronglyConnectedSpace (sp61) :=
  propLogic5 _ _ _ Shared01.fact94 Shared02.fact536 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  have _h5371 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5372 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(TotallyDisconnectedSpace (sp61)) :=
  have _h5375 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5376 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(TotallySeparatedSpace (sp61)) :=
  have _h5379 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5380 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(ZeroDimensionalSpace (sp61)) :=
  have _h5383 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5384 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  have _h5387 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5388 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(DiscreteTopology (sp61)) :=
  have _h5391 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  have _h5394 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5395 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  have _h5398 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5399 : Nonempty TopologyByExample.IntegerBroom := condition1393
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic99 _ _ _ _ _ Shared01.fact89 Shared02.fact533
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : CompactSpace (sp61) :=
  propLogic5 _ _ _ Shared01.fact89 Shared02.fact522 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ParacompactSpace (sp61) :=
  propLogic101 _ _ _ Shared01.fact89 Shared02.fact545
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(T0Space (sp70)) :=
  have _h5408 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5409 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (CofiniteTopology ℕ)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(T1Space (sp70)) :=
  have _h5412 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5413 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (CofiniteTopology ℕ)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(T2Space (sp70)) :=
  have _h5416 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5417 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X := (CofiniteTopology ℕ)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(T25Space (sp70)) :=
  have _h5420 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5421 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  have _h5424 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5425 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(RegularSpace (sp70)) :=
  have _h5428 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5429 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(CompletelyRegularSpace (sp70)) :=
  have _h5432 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5433 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(NormalSpace (sp70)) :=
  have _h5436 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(CompletelyNormalSpace (sp70)) :=
  have _h5439 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(PerfectlyNormalSpace (sp70)) :=
  have _h5442 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared02.fact201 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : PreconnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact189 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℕ)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h5447 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5448 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact2474 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : LocallyConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact199 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(LocallyPathConnectedSpace (sp70)) :=
  have _h5455 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5456 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact2477 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic167 _ _ _ Shared02.fact204 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℕ)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact2479 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : TopologyByExample.StronglyConnectedSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact177 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  have _h5467 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5468 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(TotallyDisconnectedSpace (sp70)) :=
  have _h5471 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5472 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TotallySeparatedSpace (sp70)) :=
  have _h5475 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5476 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h5479 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5480 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  have _h5483 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5484 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(DiscreteTopology (sp70)) :=
  have _h5487 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared02.fact192 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  have _h5490 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5491 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  have _h5494 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5495 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic99 _ _ _ _ _ Shared02.fact172 Shared03.fact1180
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℕ)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : CompactSpace (sp70) :=
  propLogic5 _ _ _ Shared02.fact172 Shared03.fact689 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℕ)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ParacompactSpace (sp70) :=
  propLogic101 _ _ _ Shared02.fact172 Shared01.fact428
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℕ)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : T0Space (sp43) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact202 Shared01.fact103
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : T1Space (sp43) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact183 Shared01.fact95
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(T2Space (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(T25Space (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(RegularSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(NormalSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : PreconnectedSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact189 Shared01.fact107
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : LocallyConnectedSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact199 Shared01.fact117
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic154 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic12 _ _ _ fact2494 fact2509 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic12 _ _ _ fact2494 fact2509 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : TopologyByExample.StronglyConnectedSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact177 Shared01.fact94
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(DiscreteTopology (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact191 Shared01.fact110
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : CompactSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact172 Shared01.fact89
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ParacompactSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared02.fact195 Shared01.fact114 Shared02.fact200 Shared01.fact119
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(T0Space (sp72)) :=
  have _h5564 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5565 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(T1Space (sp72)) :=
  have _h5568 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5569 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(T2Space (sp72)) :=
  have _h5572 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5573 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(T25Space (sp72)) :=
  have _h5576 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5577 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  have _h5580 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5581 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(RegularSpace (sp72)) :=
  have _h5584 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5585 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(CompletelyRegularSpace (sp72)) :=
  have _h5588 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5589 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(NormalSpace (sp72)) :=
  have _h5592 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(CompletelyNormalSpace (sp72)) :=
  have _h5595 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(PerfectlyNormalSpace (sp72)) :=
  have _h5598 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : PreconnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact107 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : TopologyByExample.PathPreconnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact120 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : TopologyByExample.ArcConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact87 Shared02.fact871 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : LocallyConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact117 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : LocallyPathConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact118 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : TopologyByExample.LocallyArcConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact116 Shared02.fact873 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact2539 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : TopologyByExample.StronglyConnectedSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact94 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  have _h5619 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5620 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TotallyDisconnectedSpace (sp72)) :=
  have _h5623 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5624 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TotallySeparatedSpace (sp72)) :=
  have _h5627 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5628 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(ZeroDimensionalSpace (sp72)) :=
  have _h5631 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5632 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  have _h5635 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5636 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(DiscreteTopology (sp72)) :=
  have _h5639 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  have _h5642 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5643 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  have _h5646 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h5647 : Nonempty (WithTopology (ℝ) ⊤) := condition1231
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic99 _ _ _ _ _ Shared01.fact89 Shared00.fact442
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℝ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : CompactSpace (sp72) :=
  propLogic5 _ _ _ Shared01.fact89 Shared00.fact428 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (CofiniteTopology ℝ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ParacompactSpace (sp72) :=
  propLogic101 _ _ _ Shared01.fact89 Shared00.fact451
    («conditional_rule.product-compact-paracompact» (X := (CofiniteTopology ℝ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : T0Space (sp29) :=
  propLogic133 _ _ fact2339 fact2339 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : T1Space (sp29) :=
  propLogic133 _ _ fact2336 fact2336 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(T2Space (sp29)) :=
  have _h5660 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5661 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2347 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(T25Space (sp29)) :=
  have _h5664 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5665 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2349 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  have _h5668 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5669 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2351 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(RegularSpace (sp29)) :=
  have _h5672 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5673 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2355 («conditional_rule.product-regular» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(CompletelyRegularSpace (sp29)) :=
  have _h5676 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5677 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2357 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(NormalSpace (sp29)) :=
  have _h5680 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic28 _ _ fact2346 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(CompletelyNormalSpace (sp29)) :=
  have _h5683 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic28 _ _ fact2360 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(PerfectlyNormalSpace (sp29)) :=
  have _h5686 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic28 _ _ fact2362 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : PreconnectedSpace (sp29) :=
  propLogic133 _ _ fact2364 fact2364 (fun _ _ ↦ «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  have _h5691 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5692 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2366 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact2564 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(LocallyConnectedSpace (sp29)) :=
  have _h5697 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5698 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2370 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(LocallyPathConnectedSpace (sp29)) :=
  have _h5701 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5702 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2372 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact2567 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp29)))

private theorem fact2569 : ¬(Subsingleton TopologyByExample.CompactDispersionCantor) :=
  propLogic1 _ _ fact2380 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic132 _ _ fact2569 fact2569
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact2570 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  have _h5713 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5714 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2345 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactDispersionCantor :=
  propLogic36 _ _ _ fact2336 fact2343 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TopologyByExample.TotallyPathDisconnectedSpace (sp29) :=
  propLogic133 _ _ fact2573 fact2573 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(TotallyDisconnectedSpace (sp29)) :=
  have _h5721 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5722 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2381 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(TotallySeparatedSpace (sp29)) :=
  have _h5725 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5726 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2383 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(ZeroDimensionalSpace (sp29)) :=
  have _h5729 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5730 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2387 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  have _h5733 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5734 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2389 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(DiscreteTopology (sp29)) :=
  have _h5737 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic28 _ _ fact2380 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  have _h5740 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5741 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2392 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  have _h5744 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  have _h5745 : Nonempty TopologyByExample.CompactDispersionCantor := condition2337
  propLogic179 _ _ fact2394 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic135 _ _ _ fact2342 fact2398
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : CompactSpace (sp29) :=
  propLogic133 _ _ fact2342 fact2342 (fun _ _ ↦ «conditional_rule.product-compact.forward» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ParacompactSpace (sp29) :=
  propLogic101 _ _ _ fact2342 fact2401 («conditional_rule.product-compact-paracompact» (X :=
    (TopologyByExample.CompactDispersionCantor)) (Y :=
    (TopologyByExample.CompactDispersionCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : T0Space (sp71) :=
  propLogic178 _ _ Shared02.fact202 Shared02.fact202 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : T1Space (sp71) :=
  propLogic178 _ _ Shared02.fact183 Shared02.fact183 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(T2Space (sp71)) :=
  propLogic179 _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(T25Space (sp71)) :=
  propLogic179 _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(RegularSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(NormalSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(PreconnectedSpace (sp71)) :=
  have _h5774 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5775 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h5778 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5779 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact2596 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : LocallyConnectedSpace (sp71) :=
  propLogic178 _ _ Shared02.fact199 Shared02.fact199 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact2595 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic8 _ _ _ fact2598 fact2596 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h5794 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h5795 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : TopologyByExample.TotallyPathDisconnectedSpace (sp71) :=
  propLogic178 _ _ Shared02.fact207 Shared02.fact207
    («conditional_rule.sum-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(DiscreteTopology (sp71)) :=
  propLogic179 _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology ℕ))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic179 _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic178 _ _ Shared02.fact191 Shared02.fact191 («conditional_rule.sum-countably-metacompact»
    (X := (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : CompactSpace (sp71) :=
  propLogic178 _ _ Shared02.fact172 Shared02.fact172 («conditional_rule.sum-compact» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ParacompactSpace (sp71) :=
  propLogic178 _ _ Shared02.fact200 Shared02.fact200 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℕ)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterCantor :=
    TopologyByExample.CompactUltrafilterCantor.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : CompactSpace TopologyByExample.CompactUltrafilterCantor :=
    TopologyByExample.CompactUltrafilterCantor.compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterCantor) :=
    TopologyByExample.CompactUltrafilterCantor.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(NormalSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic200 _ _ _ _ fact2616 fact2615 fact2617 (fun _ _ _ ↦
    «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(CompletelyNormalSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2618 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : T0Space TopologyByExample.CompactUltrafilterCantor :=
  propLogic189 _ _ _ fact2615 fact2619 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X :=
    (TopologyByExample.CompactUltrafilterCantor)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterCantor) :=
    TopologyByExample.CompactUltrafilterCantor.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : T1Space TopologyByExample.CompactUltrafilterCantor :=
  propLogic202 _ _ _ _ fact2615 fact2621 fact2619 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X :=
    (TopologyByExample.CompactUltrafilterCantor)) (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(T2Space TopologyByExample.CompactUltrafilterCantor) :=
  propLogic9 _ _ _ fact2616 fact2618 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(T25Space TopologyByExample.CompactUltrafilterCantor) :=
  propLogic1 _ _ fact2623 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2624 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ParacompactSpace TopologyByExample.CompactUltrafilterCantor :=
  propLogic4 _ _ fact2616 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(RegularSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic27 _ _ _ fact2626 fact2618 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(CompletelyRegularSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2627 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(PerfectlyNormalSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic1 _ _ fact2619 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : PreconnectedSpace TopologyByExample.CompactUltrafilterCantor :=
  propLogic4 _ _ fact2615 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic11 _ _ _ fact2615 fact2617 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2631 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(LocallyConnectedSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic11 _ _ _ fact2615 fact2617 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(LocallyPathConnectedSpace TopologyByExample.CompactUltrafilterCantor)
    :=
  propLogic1 _ _ fact2633 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2634 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterCantor :=
  propLogic36 _ _ _ fact2622 fact2615 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

private theorem condition2637 : Nonempty TopologyByExample.CompactUltrafilterCantor := by
  have h5857 : Nonempty TopologyByExample.CompactUltrafilterCantor := inferInstance
  exact h5857

private theorem fact2638 : ¬(Subsingleton TopologyByExample.CompactUltrafilterCantor) :=
  have _h5858 : Nonempty TopologyByExample.CompactUltrafilterCantor := condition2637
  propLogic1 _ _ fact2621 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TotallyDisconnectedSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic9 _ _ _ fact2630 fact2638 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TotallySeparatedSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic1 _ _ fact2623 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

private theorem fact2641 : ¬(IndiscreteTopology TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2631 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(ZeroDimensionalSpace TopologyByExample.CompactUltrafilterCantor) :=
  propLogic9 _ _ _ fact2630 fact2641 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic11 _ _ _ fact2615 fact2617 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(DiscreteTopology TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2633 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2623 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUltrafilterCantor) :=
  propLogic0 _ _ fact2645 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CompactUltrafilterCantor)))

private theorem fact2647 : CountablyCompactSpace TopologyByExample.CompactUltrafilterCantor :=
  propLogic4 _ _ fact2616 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

private theorem fact2648 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompactUltrafilterCantor :=
  propLogic4 _ _ fact2647 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUltrafilterCantor :=
  propLogic3 _ _ fact2648 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompactUltrafilterCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
    TopologyByExample.CompactUltrafilterDoubledCantor.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
    TopologyByExample.CompactUltrafilterDoubledCantor.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(LocallyConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
    TopologyByExample.CompactUltrafilterDoubledCantor.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(LocallyPathConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic1 _ _ fact2652 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2654 : ¬(AlexandrovDiscrete TopologyByExample.CompactUltrafilterDoubledCantor)
    :=
  propLogic0 _ _ fact2653 (fun _ ↦ «conditional_rule.alexandrov-implies-locally-path-connected» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2655 : ¬(Finite TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic1 _ _ fact2654 (fun _ ↦ «conditional_rule.finite-implies-alexandrov» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : T1Space TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic202 _ _ _ _ fact2650 fact2651 fact2655 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (h1 := h1) (h3 := h3))

private theorem condition2657 : Nonempty TopologyByExample.CompactUltrafilterDoubledCantor := by
  have h5891 : Nonempty TopologyByExample.CompactUltrafilterDoubledCantor := inferInstance
  exact h5891

private theorem fact2658 : TopologyByExample.HasClosedPoint
    TopologyByExample.CompactUltrafilterDoubledCantor :=
  have _h5892 : Nonempty TopologyByExample.CompactUltrafilterDoubledCantor := condition2657
  propLogic3 _ _ fact2656 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : T0Space TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic189 _ _ _ fact2650 fact2655 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : T0Space (sp6) :=
  propLogic203 _ _ _ fact2658 fact2658 fact2659 fact2659 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : T1Space (sp6) :=
  propLogic203 _ _ _ fact2658 fact2658 fact2656 fact2656 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : CompactSpace TopologyByExample.CompactUltrafilterDoubledCantor :=
    TopologyByExample.CompactUltrafilterDoubledCantor.compactSpace

private theorem fact2663 : ¬(Subsingleton TopologyByExample.CompactUltrafilterDoubledCantor) :=
  have _h5902 : Nonempty TopologyByExample.CompactUltrafilterDoubledCantor := condition2657
  propLogic1 _ _ fact2651 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(T2Space TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic204 _ _ _ _ fact2662 fact2650 fact2663 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(T2Space (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2664 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(T25Space TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic1 _ _ fact2664 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ¬(T25Space (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2666 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
    TopologyByExample.CompactUltrafilterDoubledCantor.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic12 _ _ _ fact2668 fact2663 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2669 («conditional_rule.wedge-functionally-hausdorff» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2671 : WeaklyLocallyCompactSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic4 _ _ fact2662 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2672 : ¬(IndiscreteTopology TopologyByExample.CompactUltrafilterDoubledCantor)
    :=
  propLogic0 _ _ fact2653 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(CompletelyRegularSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic2 _ _ _ fact2668 fact2672 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(RegularSpace TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic39 _ _ _ fact2671 fact2673 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(RegularSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2674 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2673 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2677 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic190 _ _ _ _ fact2650 fact2651 fact2655 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-finite» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(NormalSpace TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic8 _ _ _ fact2668 fact2677 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(NormalSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2678 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(CompletelyNormalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic0 _ _ fact2678 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2680 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(PerfectlyNormalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic1 _ _ fact2680 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2682 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : PreconnectedSpace TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic3 _ _ fact2668 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : PreconnectedSpace (sp6) :=
  propLogic207 _ _ _ fact2658 fact2658 fact2684 fact2684 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic36 _ _ _ fact2656 fact2650 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic2 _ _ _ fact2686 fact2663 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2687 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic12 _ _ _ fact2650 fact2663 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2689 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2652 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2653 («conditional_rule.wedge-locally-path-connected» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic0 _ _ fact2653 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2693 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem condition2695 : Nontrivial TopologyByExample.CompactUltrafilterDoubledCantor := by
  have h5963 : Nontrivial TopologyByExample.CompactUltrafilterDoubledCantor := inferInstance
  exact h5963

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  have _h5964 : Nontrivial TopologyByExample.CompactUltrafilterDoubledCantor := condition2695
  propLogic208 _ _ _ _ fact2658 fact2658 fact2684 fact2684 fact2651
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact2696 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : TopologyByExample.StronglyConnectedSpace (sp6) :=
  propLogic203 _ _ _ fact2658 fact2658 fact2668 fact2668
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : TopologyByExample.TotallyPathDisconnectedSpace (sp6) :=
  propLogic203 _ _ _ fact2658 fact2658 fact2686 fact2686
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(DiscreteTopology TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic0 _ _ fact2652 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic9 _ _ _ fact2684 fact2700 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2701 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TotallySeparatedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic1 _ _ fact2664 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2703 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(ZeroDimensionalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic9 _ _ _ fact2684 fact2672 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2705 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic209 _ _ _ _ fact2650 fact2651 fact2652 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2707 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(DiscreteTopology (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2700 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic0 _ _ fact2664 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic205 _ _ _ fact2658 fact2658 fact2710 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) :=
  propLogic0 _ _ fact2710 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic206 _ _ _ fact2658 fact2658 fact2712 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2714 : CountablyCompactSpace TopologyByExample.CompactUltrafilterDoubledCantor
    :=
  propLogic4 _ _ fact2662 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

private theorem fact2715 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic4 _ _ fact2714 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic3 _ _ fact2715 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic207 _ _ _ fact2658 fact2658 fact2716 fact2716
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : CompactSpace (sp6) :=
  propLogic207 _ _ _ fact2658 fact2658 fact2662 fact2662 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ParacompactSpace TopologyByExample.CompactUltrafilterDoubledCantor :=
  propLogic4 _ _ fact2662 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : ParacompactSpace (sp6) :=
  propLogic203 _ _ _ fact2658 fact2658 fact2719 fact2719 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.CompactUltrafilterDoubledCantor)) (Y :=
    (TopologyByExample.CompactUltrafilterDoubledCantor)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterTopology :=
    TopologyByExample.CompactUltrafilterTopology.totallyPathDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : T1Space TopologyByExample.CompactUltrafilterTopology :=
  propLogic3 _ _ fact2721 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : T0Space TopologyByExample.CompactUltrafilterTopology :=
  propLogic3 _ _ fact2722 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : CompactSpace TopologyByExample.CompactUltrafilterTopology :=
    TopologyByExample.CompactUltrafilterTopology.compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterTopology :=
    TopologyByExample.CompactUltrafilterTopology.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterTopology) :=
    TopologyByExample.CompactUltrafilterTopology.not_hasDispersionPoint

private theorem condition2727 : Nonempty TopologyByExample.CompactUltrafilterTopology := by
  have h6020 : Nonempty TopologyByExample.CompactUltrafilterTopology := inferInstance
  exact h6020

private theorem fact2728 : ¬(Subsingleton TopologyByExample.CompactUltrafilterTopology) :=
  have _h6021 : Nonempty TopologyByExample.CompactUltrafilterTopology := condition2727
  propLogic1 _ _ fact2726 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(T2Space TopologyByExample.CompactUltrafilterTopology) :=
  propLogic204 _ _ _ _ fact2724 fact2725 fact2728 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(T25Space TopologyByExample.CompactUltrafilterTopology) :=
  propLogic1 _ _ fact2729 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : LocallyConnectedSpace TopologyByExample.CompactUltrafilterTopology :=
    TopologyByExample.CompactUltrafilterTopology.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterTopology :=
  propLogic41 _ _ _ fact2725 fact2731 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic12 _ _ _ fact2732 fact2728 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(RegularSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic12 _ _ _ fact2723 fact2730 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(CompletelyRegularSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic38 _ _ _ fact2723 fact2733 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic2 _ _ _ fact2721 fact2728 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

private theorem fact2737 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic1 _ _ fact2736 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ¬(NormalSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic8 _ _ _ fact2732 fact2737 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(CompletelyNormalSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic0 _ _ fact2738 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(PerfectlyNormalSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic1 _ _ fact2739 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : PreconnectedSpace TopologyByExample.CompactUltrafilterTopology :=
  propLogic4 _ _ fact2725 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

private theorem fact2742 : Countable TopologyByExample.CompactUltrafilterTopology := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic12 _ _ _ fact2742 fact2728 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(LocallyPathConnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic11 _ _ _ fact2741 fact2736 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(DiscreteTopology TopologyByExample.CompactUltrafilterTopology) :=
  propLogic66 _ _ _ fact2741 fact2728 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic9 _ _ _ fact2725 fact2745 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic9 _ _ _ fact2741 fact2728 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(TotallySeparatedSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic1 _ _ fact2729 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(ZeroDimensionalSpace TopologyByExample.CompactUltrafilterTopology) :=
  propLogic1 _ _ fact2735 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic8 _ _ _ fact2722 fact2747 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic0 _ _ fact2729 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUltrafilterTopology) :=
  propLogic197 _ _ _ _ fact2731 fact2721 fact2745 (fun _ _ _ ↦
    «conditional_rule.discrete-of-locally-connected-completely-metrizable-totally-path-disconnected»
    (X := (TopologyByExample.CompactUltrafilterTopology)))

private theorem fact2753 : CountablyCompactSpace TopologyByExample.CompactUltrafilterTopology :=
  propLogic4 _ _ fact2724 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

private theorem fact2754 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompactUltrafilterTopology :=
  propLogic4 _ _ fact2753 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUltrafilterTopology :=
  propLogic3 _ _ fact2754 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : ParacompactSpace TopologyByExample.CompactUltrafilterTopology :=
  propLogic4 _ _ fact2724 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CompactUltrafilterTopology)))
-- 110000000000010000000000000000: sum(cofinite-naturals, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness70 : (T0Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane))) ∧ (T1Space
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.RadialPlane)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6, fact7,
    fact8, fact9, fact12, fact13, fact14, fact15, fact16, fact17, fact18, fact20, fact21, fact19,
    fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29, fact30, fact31⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises70 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)) = (fun
    i ↦ (8195 : Nat).testBit i.val) :=
  Core.mk_realises 8195 (dec_true fact0) (dec_true fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact12) (dec_false fact13) (dec_false fact14) (dec_true fact15)
    (dec_false fact16) (dec_false fact17) (dec_false fact18) (dec_false fact20) (dec_false fact21)
    (dec_false fact19) (dec_false fact22) (dec_false fact23) (dec_false fact24) (dec_false fact25)
    (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29) (dec_false fact30)
    (dec_false fact31)

/-- Existence of the indicated topological profile. -/
theorem existsRow70 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8195 :
    Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises70⟩
-- 110000000010010000000000000000: wedge(cofinite-naturals, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness89 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)))) := ⟨fact32, fact33, fact34, fact35, fact36, fact37, fact38,
    fact39, fact40, fact41, fact42, fact43, fact44, fact45, fact46, fact47, fact49, fact50, fact51,
    fact48, fact52, fact53, fact54, fact55, fact56, fact57, fact58, fact59, fact60, fact61⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises89 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)) = (fun i ↦ (9219 : Nat).testBit i.val) :=
  Core.mk_realises 9219 (dec_true fact32) (dec_true fact33) (dec_false fact34) (dec_false fact35)
    (dec_false fact36) (dec_false fact37) (dec_false fact38) (dec_false fact39) (dec_false fact40)
    (dec_false fact41) (dec_true fact42) (dec_false fact43) (dec_false fact44) (dec_true fact45)
    (dec_false fact46) (dec_false fact47) (dec_false fact49) (dec_false fact50) (dec_false fact51)
    (dec_false fact48) (dec_false fact52) (dec_false fact53) (dec_false fact54) (dec_false fact55)
    (dec_false fact56) (dec_false fact57) (dec_false fact58) (dec_false fact59) (dec_false fact60)
    (dec_false fact61)

/-- Existence of the indicated topological profile. -/
theorem existsRow89 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9219 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.RadialPlane)),
    inferInstance, realises89⟩
-- 110000000000011100000000000000: sum(cofinite-with-discrete-tail, cofinite-with-discrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness171 : (T0Space ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (T1Space
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail)))
    ∧ (¬(T2Space ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(T25Space
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CofiniteWithDiscreteTail)
    ⊕ (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(RegularSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(NormalSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail)))
    ∧ (LocallyPathConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail)))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail)
    ⊕ (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)))) := ⟨fact63, fact64, fact65, fact66, fact67,
    fact68, fact69, fact70, fact71, fact72, fact74, fact75, fact76, fact77, fact78, fact79, fact80,
    fact82, fact83, fact81, fact84, fact85, fact86, fact87, fact88, fact89, fact90, fact91, fact92,
    fact93⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises171 : Core.studyRow ((TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)) = (fun i ↦ (57347 : Nat).testBit i.val) :=
  Core.mk_realises 57347 (dec_true fact63) (dec_true fact64) (dec_false fact65) (dec_false fact66)
    (dec_false fact67) (dec_false fact68) (dec_false fact69) (dec_false fact70) (dec_false fact71)
    (dec_false fact72) (dec_false fact74) (dec_false fact75) (dec_false fact76) (dec_true fact77)
    (dec_true fact78) (dec_true fact79) (dec_false fact80) (dec_false fact82) (dec_false fact83)
    (dec_false fact81) (dec_false fact84) (dec_false fact85) (dec_false fact86) (dec_false fact87)
    (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92)
    (dec_false fact93)

/-- Existence of the indicated topological profile. -/
theorem existsRow171 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57347
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteWithDiscreteTail) ⊕ (TopologyByExample.CofiniteWithDiscreteTail)),
    inferInstance, realises171⟩
-- 110000000011111100000000000000: uniform-cone(cofinite-with-discrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness193 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)))) := ⟨fact94, fact95, fact96, fact97, fact98,
    fact99, fact100, fact101, fact102, fact103, fact105, fact104, fact106, fact107, fact108,
    fact109, fact110, fact111, fact112, fact115, fact116, fact117, fact118, fact119, fact114,
    fact113, fact120, fact121, fact122, fact123⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises193 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)) = (fun i ↦ (64515 : Nat).testBit i.val) :=
  Core.mk_realises 64515 (dec_true fact94) (dec_true fact95) (dec_false fact96) (dec_false fact97)
    (dec_false fact98) (dec_false fact99) (dec_false fact100) (dec_false fact101) (dec_false
    fact102) (dec_false fact103) (dec_true fact105) (dec_true fact104) (dec_true fact106) (dec_true
    fact107) (dec_true fact108) (dec_true fact109) (dec_false fact110) (dec_false fact111)
    (dec_false fact112) (dec_false fact115) (dec_false fact116) (dec_false fact117) (dec_false
    fact118) (dec_false fact119) (dec_false fact114) (dec_false fact113) (dec_false fact120)
    (dec_false fact121) (dec_false fact122) (dec_false fact123)

/-- Existence of the indicated topological profile. -/
theorem existsRow193 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64515
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.CofiniteWithDiscreteTail)), inferInstance,
    realises193⟩
-- 110000000011000000100000000000: wedge( hewitt-telophase, wedge( hewitt-condensed-comb,
--   cofinite-with-discrete-tail))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness222 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))) := ⟨fact126, fact128, fact129, fact130,
    fact131, fact132, fact133, fact134, fact135, fact136, fact138, fact140, fact141, fact143,
    fact145, fact147, fact152, fact153, fact155, fact156, fact157, fact158, fact159, fact160,
    fact161, fact162, fact163, fact165, fact166, fact167⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises222 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))) = (fun i
    ↦ (265219 : Nat).testBit i.val) :=
  Core.mk_realises 265219 (dec_true fact126) (dec_true fact128) (dec_false fact129) (dec_false
    fact130) (dec_false fact131) (dec_false fact132) (dec_false fact133) (dec_false fact134)
    (dec_false fact135) (dec_false fact136) (dec_true fact138) (dec_true fact140) (dec_false
    fact141) (dec_false fact143) (dec_false fact145) (dec_false fact147) (dec_false fact152)
    (dec_false fact153) (dec_true fact155) (dec_false fact156) (dec_false fact157) (dec_false
    fact158) (dec_false fact159) (dec_false fact160) (dec_false fact161) (dec_false fact162)
    (dec_false fact163) (dec_false fact165) (dec_false fact166) (dec_false fact167)

/-- Existence of the indicated topological profile. -/
theorem existsRow222 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265219
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))), inferInstance, realises222⟩
-- 110000000011100000100000000000: wedge(cofinite-with-discrete-tail, hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness230 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)))) :=
    ⟨fact168, fact169, fact170, fact171, fact172, fact173, fact174, fact175, fact176, fact177,
    fact178, fact179, fact180, fact181, fact182, fact183, fact185, fact186, fact187, fact188,
    fact189, fact190, fact191, fact192, fact193, fact194, fact195, fact196, fact197, fact198⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises230 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)) = (fun i
    ↦ (269315 : Nat).testBit i.val) :=
  Core.mk_realises 269315 (dec_true fact168) (dec_true fact169) (dec_false fact170) (dec_false
    fact171) (dec_false fact172) (dec_false fact173) (dec_false fact174) (dec_false fact175)
    (dec_false fact176) (dec_false fact177) (dec_true fact178) (dec_true fact179) (dec_true
    fact180) (dec_false fact181) (dec_false fact182) (dec_false fact183) (dec_false fact185)
    (dec_false fact186) (dec_true fact187) (dec_false fact188) (dec_false fact189) (dec_false
    fact190) (dec_false fact191) (dec_false fact192) (dec_false fact193) (dec_false fact194)
    (dec_false fact195) (dec_false fact196) (dec_false fact197) (dec_false fact198)

/-- Existence of the indicated topological profile. -/
theorem existsRow230 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269315
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedComb)), inferInstance, realises230⟩
-- 110000000010010000100000000000: wedge(kirch-space, cofinite-with-discrete-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness241 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)))) := ⟨fact199, fact200, fact201, fact202,
    fact203, fact204, fact205, fact206, fact207, fact208, fact209, fact210, fact211, fact212,
    fact213, fact214, fact215, fact216, fact217, fact218, fact219, fact220, fact221, fact222,
    fact223, fact224, fact225, fact226, fact227, fact228⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises241 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)) = (fun i ↦ (271363
    : Nat).testBit i.val) :=
  Core.mk_realises 271363 (dec_true fact199) (dec_true fact200) (dec_false fact201) (dec_false
    fact202) (dec_false fact203) (dec_false fact204) (dec_false fact205) (dec_false fact206)
    (dec_false fact207) (dec_false fact208) (dec_true fact209) (dec_false fact210) (dec_false
    fact211) (dec_true fact212) (dec_false fact213) (dec_false fact214) (dec_false fact215)
    (dec_false fact216) (dec_true fact217) (dec_false fact218) (dec_false fact219) (dec_false
    fact220) (dec_false fact221) (dec_false fact222) (dec_false fact223) (dec_false fact224)
    (dec_false fact225) (dec_false fact226) (dec_false fact227) (dec_false fact228)

/-- Existence of the indicated topological profile. -/
theorem existsRow241 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271363
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CofiniteWithDiscreteTail)), inferInstance, realises241⟩
-- 110000000011010000100000000000: wedge( hewitt-telophase, wedge( hewitt-condensed-bernstein-cone,
--   cofinite-with-discrete-tail))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness248 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))) := ⟨fact231, fact233, fact234, fact235,
    fact236, fact237, fact238, fact239, fact240, fact241, fact243, fact245, fact246, fact248,
    fact250, fact252, fact255, fact256, fact258, fact259, fact260, fact261, fact262, fact263,
    fact264, fact265, fact266, fact268, fact269, fact270⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises248 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail)))
    = (fun i ↦ (273411 : Nat).testBit i.val) :=
  Core.mk_realises 273411 (dec_true fact231) (dec_true fact233) (dec_false fact234) (dec_false
    fact235) (dec_false fact236) (dec_false fact237) (dec_false fact238) (dec_false fact239)
    (dec_false fact240) (dec_false fact241) (dec_true fact243) (dec_true fact245) (dec_false
    fact246) (dec_true fact248) (dec_false fact250) (dec_false fact252) (dec_false fact255)
    (dec_false fact256) (dec_true fact258) (dec_false fact259) (dec_false fact260) (dec_false
    fact261) (dec_false fact262) (dec_false fact263) (dec_false fact264) (dec_false fact265)
    (dec_false fact266) (dec_false fact268) (dec_false fact269) (dec_false fact270)

/-- Existence of the indicated topological profile. -/
theorem existsRow248 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273411
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))), inferInstance, realises248⟩
-- 110000000011110000100000000000: wedge( cofinite-with-discrete-tail,
--   hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness256 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedBernsteinCone)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact271, fact272, fact273, fact274,
    fact275, fact276, fact277, fact278, fact279, fact280, fact281, fact282, fact283, fact284,
    fact285, fact286, fact288, fact289, fact290, fact291, fact292, fact293, fact294, fact295,
    fact296, fact297, fact298, fact299, fact300, fact301⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises256 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedBernsteinCone))
    = (fun i ↦ (277507 : Nat).testBit i.val) :=
  Core.mk_realises 277507 (dec_true fact271) (dec_true fact272) (dec_false fact273) (dec_false
    fact274) (dec_false fact275) (dec_false fact276) (dec_false fact277) (dec_false fact278)
    (dec_false fact279) (dec_false fact280) (dec_true fact281) (dec_true fact282) (dec_true
    fact283) (dec_true fact284) (dec_false fact285) (dec_false fact286) (dec_false fact288)
    (dec_false fact289) (dec_true fact290) (dec_false fact291) (dec_false fact292) (dec_false
    fact293) (dec_false fact294) (dec_false fact295) (dec_false fact296) (dec_false fact297)
    (dec_false fact298) (dec_false fact299) (dec_false fact300) (dec_false fact301)

/-- Existence of the indicated topological profile. -/
theorem existsRow256 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277507
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteWithDiscreteTail)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises256⟩
-- 110000000011011000100000000000: wedge( wedge( hewitt-star-doubled-circle,
--   cofinite-with-discrete-tail), hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness267 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)))) := ⟨fact304, fact306, fact307, fact308, fact309,
    fact310, fact311, fact312, fact313, fact314, fact316, fact318, fact319, fact321, fact323,
    fact325, fact328, fact329, fact331, fact332, fact333, fact334, fact335, fact336, fact337,
    fact338, fact339, fact341, fact342, fact343⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises267 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)) = (fun i ↦
    (289795 : Nat).testBit i.val) :=
  Core.mk_realises 289795 (dec_true fact304) (dec_true fact306) (dec_false fact307) (dec_false
    fact308) (dec_false fact309) (dec_false fact310) (dec_false fact311) (dec_false fact312)
    (dec_false fact313) (dec_false fact314) (dec_true fact316) (dec_true fact318) (dec_false
    fact319) (dec_true fact321) (dec_true fact323) (dec_false fact325) (dec_false fact328)
    (dec_false fact329) (dec_true fact331) (dec_false fact332) (dec_false fact333) (dec_false
    fact334) (dec_false fact335) (dec_false fact336) (dec_false fact337) (dec_false fact338)
    (dec_false fact339) (dec_false fact341) (dec_false fact342) (dec_false fact343)

/-- Existence of the indicated topological profile. -/
theorem existsRow267 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289795
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.HewittTelophase)), inferInstance, realises267⟩
-- 100000000011111000100000000000: wedge( wedge( hewitt-star-doubled-circle,
--   cofinite-with-discrete-tail), overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness274 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) := ⟨fact344, fact345, fact346, fact347, fact348,
    fact349, fact350, fact351, fact352, fact353, fact354, fact355, fact357, fact358, fact359,
    fact360, fact363, fact364, fact365, fact366, fact367, fact368, fact369, fact370, fact361,
    fact371, fact372, fact373, fact375, fact377⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises274 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)) = (fun i
    ↦ (293889 : Nat).testBit i.val) :=
  Core.mk_realises 293889 (dec_true fact344) (dec_false fact345) (dec_false fact346) (dec_false
    fact347) (dec_false fact348) (dec_false fact349) (dec_false fact350) (dec_false fact351)
    (dec_false fact352) (dec_false fact353) (dec_true fact354) (dec_true fact355) (dec_true
    fact357) (dec_true fact358) (dec_true fact359) (dec_false fact360) (dec_false fact363)
    (dec_false fact364) (dec_true fact365) (dec_false fact366) (dec_false fact367) (dec_false
    fact368) (dec_false fact369) (dec_false fact370) (dec_false fact361) (dec_false fact371)
    (dec_false fact372) (dec_false fact373) (dec_false fact375) (dec_false fact377)

/-- Existence of the indicated topological profile. -/
theorem existsRow274 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (293889
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises274⟩
-- 000000000011011100100000000000: wedge( wedge( hewitt-telophase, cofinite-with-discrete-tail),
--   open-extension( interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness281 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) := ⟨fact379,
    fact380, fact381, fact382, fact383, fact384, fact385, fact387, fact388, fact389, fact391,
    fact393, fact395, fact397, fact399, fact401, fact402, fact403, fact405, fact406, fact407,
    fact408, fact409, fact410, fact411, fact412, fact413, fact415, fact417, fact419⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises281 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) = (fun i ↦ (322560 : Nat).testBit i.val) :=
  Core.mk_realises 322560 (dec_false fact379) (dec_false fact380) (dec_false fact381) (dec_false
    fact382) (dec_false fact383) (dec_false fact384) (dec_false fact385) (dec_false fact387)
    (dec_false fact388) (dec_false fact389) (dec_true fact391) (dec_true fact393) (dec_false
    fact395) (dec_true fact397) (dec_true fact399) (dec_true fact401) (dec_false fact402)
    (dec_false fact403) (dec_true fact405) (dec_false fact406) (dec_false fact407) (dec_false
    fact408) (dec_false fact409) (dec_false fact410) (dec_false fact411) (dec_false fact412)
    (dec_false fact413) (dec_false fact415) (dec_false fact417) (dec_false fact419)

/-- Existence of the indicated topological profile. -/
theorem existsRow281 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (322560
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))), inferInstance,
    realises281⟩
-- 100000000011011100100000000000: wedge( wedge( hewitt-telophase, cofinite-with-discrete-tail),
--   overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness282 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)))) := ⟨fact421, fact422, fact423, fact424, fact425,
    fact426, fact427, fact428, fact429, fact430, fact431, fact432, fact433, fact434, fact435,
    fact436, fact438, fact439, fact440, fact441, fact442, fact443, fact444, fact445, fact437,
    fact446, fact447, fact448, fact449, fact450⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises282 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)) = (fun i
    ↦ (322561 : Nat).testBit i.val) :=
  Core.mk_realises 322561 (dec_true fact421) (dec_false fact422) (dec_false fact423) (dec_false
    fact424) (dec_false fact425) (dec_false fact426) (dec_false fact427) (dec_false fact428)
    (dec_false fact429) (dec_false fact430) (dec_true fact431) (dec_true fact432) (dec_false
    fact433) (dec_true fact434) (dec_true fact435) (dec_true fact436) (dec_false fact438)
    (dec_false fact439) (dec_true fact440) (dec_false fact441) (dec_false fact442) (dec_false
    fact443) (dec_false fact444) (dec_false fact445) (dec_false fact437) (dec_false fact446)
    (dec_false fact447) (dec_false fact448) (dec_false fact449) (dec_false fact450)

/-- Existence of the indicated topological profile. -/
theorem existsRow282 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (322561
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises282⟩
-- 000000000011111100100000000000: product(cofinite-with-discrete-tail, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness284 : (¬(T0Space ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology
    Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail)
    × (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CofiniteWithDiscreteTail)
    × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool
    ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CofiniteWithDiscreteTail)
    × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CofiniteWithDiscreteTail)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CofiniteWithDiscreteTail) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)))) := ⟨fact452, fact453,
    fact454, fact455, fact456, fact457, fact458, fact459, fact460, fact461, fact462, fact463,
    fact464, fact465, fact466, fact467, fact468, fact469, fact470, fact471, fact472, fact473,
    fact474, fact475, fact476, fact477, fact478, fact479, fact480, fact481⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises284 : Core.studyRow ((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology
    Bool ⊤)) = (fun i ↦ (326656 : Nat).testBit i.val) :=
  Core.mk_realises 326656 (dec_false fact452) (dec_false fact453) (dec_false fact454) (dec_false
    fact455) (dec_false fact456) (dec_false fact457) (dec_false fact458) (dec_false fact459)
    (dec_false fact460) (dec_false fact461) (dec_true fact462) (dec_true fact463) (dec_true
    fact464) (dec_true fact465) (dec_true fact466) (dec_true fact467) (dec_false fact468)
    (dec_false fact469) (dec_true fact470) (dec_false fact471) (dec_false fact472) (dec_false
    fact473) (dec_false fact474) (dec_false fact475) (dec_false fact476) (dec_false fact477)
    (dec_false fact478) (dec_false fact479) (dec_false fact480) (dec_false fact481)

/-- Existence of the indicated topological profile. -/
theorem existsRow284 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326656
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology Bool ⊤)), inferInstance,
    realises284⟩
-- 100000000011111100100000000000: product(cofinite-reals, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness285 : (T0Space ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧ (¬(T1Space
    ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space ((CofiniteTopology ℝ) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) × (Topology.WithUpper
    ℝ)))) ∧ (¬(RegularSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(CompletelyRegularSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology
    ℝ) × (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) ×
    (Topology.WithUpper ℝ)))) ∧ (PreconnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))
    ∧ (TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (LocallyPathConnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) ∧
    (¬(ParacompactSpace ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)))) := ⟨fact482, fact485,
    fact486, fact487, fact488, fact489, fact490, fact491, fact492, fact493, fact494, fact495,
    fact496, fact497, fact498, fact499, fact500, fact501, fact502, fact503, fact504, fact505,
    fact506, fact507, fact508, fact509, fact510, fact511, fact512, fact513⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises285 : Core.studyRow ((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)) = (fun i ↦
    (326657 : Nat).testBit i.val) :=
  Core.mk_realises 326657 (dec_true fact482) (dec_false fact485) (dec_false fact486) (dec_false
    fact487) (dec_false fact488) (dec_false fact489) (dec_false fact490) (dec_false fact491)
    (dec_false fact492) (dec_false fact493) (dec_true fact494) (dec_true fact495) (dec_true
    fact496) (dec_true fact497) (dec_true fact498) (dec_true fact499) (dec_false fact500)
    (dec_false fact501) (dec_true fact502) (dec_false fact503) (dec_false fact504) (dec_false
    fact505) (dec_false fact506) (dec_false fact507) (dec_false fact508) (dec_false fact509)
    (dec_false fact510) (dec_false fact511) (dec_false fact512) (dec_false fact513)

/-- Existence of the indicated topological profile. -/
theorem existsRow285 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326657
    : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (Topology.WithUpper ℝ)), inferInstance, realises285⟩
-- 110000000011111100100000000000: cofinite-with-discrete-tail

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness286 : (T0Space TopologyByExample.CofiniteWithDiscreteTail) ∧ (T1Space
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (¬(T2Space
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(T25Space
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(RegularSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(NormalSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (PreconnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (LocallyConnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (LocallyPathConnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(DiscreteTopology
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(CompactSpace
    TopologyByExample.CofiniteWithDiscreteTail)) ∧ (¬(ParacompactSpace
    TopologyByExample.CofiniteWithDiscreteTail)) := ⟨fact62, Shared00.fact211, Shared00.fact229,
    Shared00.fact233, Shared00.fact220, Shared00.fact227, Shared00.fact216, Shared00.fact213,
    Shared00.fact214, Shared00.fact205, Shared00.fact218, Shared00.fact217, Shared00.fact196,
    Shared00.fact224, Shared00.fact225, Shared00.fact197, Shared00.fact202, Shared00.fact223,
    Shared00.fact209, Shared00.fact231, Shared00.fact230, Shared00.fact232, Shared00.fact234,
    Shared00.fact228, Shared00.fact201, Shared00.fact206, Shared00.fact207, Shared00.fact198,
    Shared00.fact204, Shared00.fact226⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises286 : Core.studyRow (TopologyByExample.CofiniteWithDiscreteTail) = (fun i ↦
    (326659 : Nat).testBit i.val) :=
  Core.mk_realises 326659 (dec_true fact62) (dec_true Shared00.fact211) (dec_false
    Shared00.fact229) (dec_false Shared00.fact233) (dec_false Shared00.fact220) (dec_false
    Shared00.fact227) (dec_false Shared00.fact216) (dec_false Shared00.fact213) (dec_false
    Shared00.fact214) (dec_false Shared00.fact205) (dec_true Shared00.fact218) (dec_true
    Shared00.fact217) (dec_true Shared00.fact196) (dec_true Shared00.fact224) (dec_true
    Shared00.fact225) (dec_true Shared00.fact197) (dec_false Shared00.fact202) (dec_false
    Shared00.fact223) (dec_true Shared00.fact209) (dec_false Shared00.fact231) (dec_false
    Shared00.fact230) (dec_false Shared00.fact232) (dec_false Shared00.fact234) (dec_false
    Shared00.fact228) (dec_false Shared00.fact201) (dec_false Shared00.fact206) (dec_false
    Shared00.fact207) (dec_false Shared00.fact198) (dec_false Shared00.fact204) (dec_false
    Shared00.fact226)

/-- Existence of the indicated topological profile. -/
theorem existsRow286 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326659
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CofiniteWithDiscreteTail), inferInstance, realises286⟩
-- 110000000011100000100000000100: wedge(cofinite-reals, hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness676 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedComb))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)))) := ⟨fact514, fact515, fact516, fact517, fact518,
    fact519, fact520, fact521, fact522, fact523, fact524, fact525, fact526, fact527, fact528,
    fact529, fact530, fact531, fact532, fact533, fact534, fact535, fact536, fact537, fact538,
    fact539, fact540, fact541, fact542, fact543⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises676 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)) = (fun i ↦ (134487043 : Nat).testBit i.val) :=
  Core.mk_realises 134487043 (dec_true fact514) (dec_true fact515) (dec_false fact516) (dec_false
    fact517) (dec_false fact518) (dec_false fact519) (dec_false fact520) (dec_false fact521)
    (dec_false fact522) (dec_false fact523) (dec_true fact524) (dec_true fact525) (dec_true
    fact526) (dec_false fact527) (dec_false fact528) (dec_false fact529) (dec_false fact530)
    (dec_false fact531) (dec_true fact532) (dec_false fact533) (dec_false fact534) (dec_false
    fact535) (dec_false fact536) (dec_false fact537) (dec_false fact538) (dec_false fact539)
    (dec_false fact540) (dec_true fact541) (dec_false fact542) (dec_false fact543)

/-- Existence of the indicated topological profile. -/
theorem existsRow676 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487043 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)), inferInstance, realises676⟩
-- 110000000010010000100000000100: wedge(kirch-space, cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness687 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (CofiniteTopology ℝ)))) := ⟨fact544, fact545, fact546, fact547, fact548, fact549, fact550,
    fact551, fact552, fact553, fact554, fact555, fact556, fact557, fact558, fact559, fact561,
    fact562, fact563, fact560, fact564, fact565, fact566, fact567, fact568, fact569, fact570,
    fact571, fact572, fact573⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises687 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)) = (fun i ↦ (134489091 : Nat).testBit
    i.val) :=
  Core.mk_realises 134489091 (dec_true fact544) (dec_true fact545) (dec_false fact546) (dec_false
    fact547) (dec_false fact548) (dec_false fact549) (dec_false fact550) (dec_false fact551)
    (dec_false fact552) (dec_false fact553) (dec_true fact554) (dec_false fact555) (dec_false
    fact556) (dec_true fact557) (dec_false fact558) (dec_false fact559) (dec_false fact561)
    (dec_false fact562) (dec_true fact563) (dec_false fact560) (dec_false fact564) (dec_false
    fact565) (dec_false fact566) (dec_false fact567) (dec_false fact568) (dec_false fact569)
    (dec_false fact570) (dec_true fact571) (dec_false fact572) (dec_false fact573)

/-- Existence of the indicated topological profile. -/
theorem existsRow687 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489091 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)),
    inferInstance, realises687⟩
-- 110000000011110000100000000100: wedge(cofinite-reals, hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness702 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact574, fact575, fact576, fact577,
    fact578, fact579, fact580, fact581, fact582, fact583, fact584, fact585, fact586, fact587,
    fact588, fact589, fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597,
    fact598, fact599, fact600, fact601, fact602, fact603⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises702 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦ (134495235 : Nat).testBit i.val)
    :=
  Core.mk_realises 134495235 (dec_true fact574) (dec_true fact575) (dec_false fact576) (dec_false
    fact577) (dec_false fact578) (dec_false fact579) (dec_false fact580) (dec_false fact581)
    (dec_false fact582) (dec_false fact583) (dec_true fact584) (dec_true fact585) (dec_true
    fact586) (dec_true fact587) (dec_false fact588) (dec_false fact589) (dec_false fact590)
    (dec_false fact591) (dec_true fact592) (dec_false fact593) (dec_false fact594) (dec_false
    fact595) (dec_false fact596) (dec_false fact597) (dec_false fact598) (dec_false fact599)
    (dec_false fact600) (dec_true fact601) (dec_false fact602) (dec_false fact603)

/-- Existence of the indicated topological profile. -/
theorem existsRow702 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495235 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises702⟩
-- 110000000000010000010000000100: sum(cofinite-naturals, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness763 : (T0Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace))) ∧ (T1Space
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.KirchSpace)))) := ⟨fact604, fact605, fact606, fact607, fact608, fact609,
    fact610, fact611, fact612, fact613, fact615, fact616, fact617, fact618, fact619, fact620,
    fact621, fact622, fact623, fact624, fact625, fact626, fact627, fact628, fact629, fact630,
    fact631, fact632, fact633, fact634⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises763 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)) = (fun
    i ↦ (134750211 : Nat).testBit i.val) :=
  Core.mk_realises 134750211 (dec_true fact604) (dec_true fact605) (dec_false fact606) (dec_false
    fact607) (dec_false fact608) (dec_false fact609) (dec_false fact610) (dec_false fact611)
    (dec_false fact612) (dec_false fact613) (dec_false fact615) (dec_false fact616) (dec_false
    fact617) (dec_true fact618) (dec_false fact619) (dec_false fact620) (dec_false fact621)
    (dec_false fact622) (dec_false fact623) (dec_true fact624) (dec_false fact625) (dec_false
    fact626) (dec_false fact627) (dec_false fact628) (dec_false fact629) (dec_false fact630)
    (dec_false fact631) (dec_true fact632) (dec_false fact633) (dec_false fact634)

/-- Existence of the indicated topological profile. -/
theorem existsRow763 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750211 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)), inferInstance, realises763⟩
-- 110000000010010000110000000100: product(cofinite-naturals, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness807 : (T0Space ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace))) ∧ (T1Space
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.KirchSpace)))) := ⟨fact635, fact636, fact637, fact638, fact639, fact640,
    fact641, fact642, fact643, fact644, fact645, fact646, fact647, fact648, fact649, fact650,
    fact651, fact652, fact653, fact654, fact655, fact656, fact657, fact658, fact659, fact660,
    fact661, fact662, fact663, fact664⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises807 : Core.studyRow ((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)) = (fun
    i ↦ (135013379 : Nat).testBit i.val) :=
  Core.mk_realises 135013379 (dec_true fact635) (dec_true fact636) (dec_false fact637) (dec_false
    fact638) (dec_false fact639) (dec_false fact640) (dec_false fact641) (dec_false fact642)
    (dec_false fact643) (dec_false fact644) (dec_true fact645) (dec_false fact646) (dec_false
    fact647) (dec_true fact648) (dec_false fact649) (dec_false fact650) (dec_false fact651)
    (dec_false fact652) (dec_true fact653) (dec_true fact654) (dec_false fact655) (dec_false
    fact656) (dec_false fact657) (dec_false fact658) (dec_false fact659) (dec_false fact660)
    (dec_false fact661) (dec_true fact662) (dec_false fact663) (dec_false fact664)

/-- Existence of the indicated topological profile. -/
theorem existsRow807 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135013379 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)), inferInstance, realises807⟩
-- 110000000000010000000000000101: sum(cofinite-naturals, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness933 : (T0Space ((CofiniteTopology ℕ) ⊕ (ℝ))) ∧ (T1Space ((CofiniteTopology ℕ) ⊕
    (ℝ))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕ (ℝ))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(RegularSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology
    ℕ) ⊕ (ℝ)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(CompletelyNormalSpace
    ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (ℝ))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology
    ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕
    (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕ (ℝ))) ∧ (¬(CompactSpace
    ((CofiniteTopology ℕ) ⊕ (ℝ)))) ∧ (ParacompactSpace ((CofiniteTopology ℕ) ⊕ (ℝ))) := ⟨fact665,
    fact666, fact667, fact668, fact669, fact670, fact671, fact672, fact673, fact674, fact676,
    fact677, fact678, fact679, fact680, fact681, fact682, fact684, fact685, fact683, fact686,
    fact687, fact688, fact689, fact690, fact691, fact692, fact693, fact694, fact695⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises933 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (ℝ)) = (fun i ↦ (671096835 :
    Nat).testBit i.val) :=
  Core.mk_realises 671096835 (dec_true fact665) (dec_true fact666) (dec_false fact667) (dec_false
    fact668) (dec_false fact669) (dec_false fact670) (dec_false fact671) (dec_false fact672)
    (dec_false fact673) (dec_false fact674) (dec_false fact676) (dec_false fact677) (dec_false
    fact678) (dec_true fact679) (dec_false fact680) (dec_false fact681) (dec_false fact682)
    (dec_false fact684) (dec_false fact685) (dec_false fact683) (dec_false fact686) (dec_false
    fact687) (dec_false fact688) (dec_false fact689) (dec_false fact690) (dec_false fact691)
    (dec_false fact692) (dec_true fact693) (dec_false fact694) (dec_true fact695)

/-- Existence of the indicated topological profile. -/
theorem existsRow933 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096835 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (ℝ)), inferInstance, realises933⟩
-- 000000000010010000000000000101: indiscrete-loop-blowup(cofinite-nat-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness944 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain))))
    ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain))) := ⟨fact700, fact701, fact711, fact712, fact713,
    fact717, fact720, fact710, fact722, fact724, fact726, fact730, fact732, fact734, fact736,
    fact737, fact738, fact739, fact740, fact741, fact742, fact743, fact744, fact745, fact746,
    fact747, fact748, fact750, fact751, fact703⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises944 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)) = (fun i ↦ (671097856 : Nat).testBit i.val) :=
  Core.mk_realises 671097856 (dec_false fact700) (dec_false fact701) (dec_false fact711) (dec_false
    fact712) (dec_false fact713) (dec_false fact717) (dec_false fact720) (dec_false fact710)
    (dec_false fact722) (dec_false fact724) (dec_true fact726) (dec_false fact730) (dec_false
    fact732) (dec_true fact734) (dec_false fact736) (dec_false fact737) (dec_false fact738)
    (dec_false fact739) (dec_false fact740) (dec_false fact741) (dec_false fact742) (dec_false
    fact743) (dec_false fact744) (dec_false fact745) (dec_false fact746) (dec_false fact747)
    (dec_false fact748) (dec_true fact750) (dec_false fact751) (dec_true fact703)

/-- Existence of the indicated topological profile. -/
theorem existsRow944 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097856 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteNatChain)), inferInstance,
    realises944⟩
-- 110000000010010000000000000101: wedge(cofinite-naturals, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness946 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (ℝ)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (ℝ)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))) := ⟨fact752, fact753, fact754,
    fact755, fact756, fact757, fact758, fact759, fact760, fact761, fact762, fact763, fact764,
    fact765, fact766, fact767, fact769, fact770, fact771, fact768, fact772, fact773, fact774,
    fact775, fact776, fact777, fact778, fact779, fact780, fact781⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises946 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ))
    = (fun i ↦ (671097859 : Nat).testBit i.val) :=
  Core.mk_realises 671097859 (dec_true fact752) (dec_true fact753) (dec_false fact754) (dec_false
    fact755) (dec_false fact756) (dec_false fact757) (dec_false fact758) (dec_false fact759)
    (dec_false fact760) (dec_false fact761) (dec_true fact762) (dec_false fact763) (dec_false
    fact764) (dec_true fact765) (dec_false fact766) (dec_false fact767) (dec_false fact769)
    (dec_false fact770) (dec_false fact771) (dec_false fact768) (dec_false fact772) (dec_false
    fact773) (dec_false fact774) (dec_false fact775) (dec_false fact776) (dec_false fact777)
    (dec_false fact778) (dec_true fact779) (dec_false fact780) (dec_true fact781)

/-- Existence of the indicated topological profile. -/
theorem existsRow946 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097859 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)), inferInstance, realises946⟩
-- 000000000011010000000000000101: indiscrete-tail-blowup(uniform-cone(cofinite-nat-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness957 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) := ⟨fact783, fact784, fact789, fact790, fact791,
    fact793, fact795, fact788, fact797, fact799, fact802, fact803, fact804, fact806, fact808,
    fact809, fact810, fact811, fact812, fact813, fact814, fact815, fact816, fact817, fact820,
    fact821, fact822, fact824, fact826, fact786⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises957 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) = (fun i ↦ (671099904 :
    Nat).testBit i.val) :=
  Core.mk_realises 671099904 (dec_false fact783) (dec_false fact784) (dec_false fact789) (dec_false
    fact790) (dec_false fact791) (dec_false fact793) (dec_false fact795) (dec_false fact788)
    (dec_false fact797) (dec_false fact799) (dec_true fact802) (dec_true fact803) (dec_false
    fact804) (dec_true fact806) (dec_false fact808) (dec_false fact809) (dec_false fact810)
    (dec_false fact811) (dec_false fact812) (dec_false fact813) (dec_false fact814) (dec_false
    fact815) (dec_false fact816) (dec_false fact817) (dec_false fact820) (dec_false fact821)
    (dec_false fact822) (dec_true fact824) (dec_false fact826) (dec_true fact786)

/-- Existence of the indicated topological profile. -/
theorem existsRow957 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671099904 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))), inferInstance, realises957⟩
-- 000000000011110000000000000101: indiscrete-loop-blowup(uniform-cone(cofinite-nat-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness967 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) := ⟨fact827, fact828, fact831, fact832, fact833,
    fact834, fact835, fact830, fact836, fact837, fact838, fact839, fact841, fact842, fact843,
    fact844, fact845, fact846, fact847, fact848, fact849, fact850, fact851, fact852, fact854,
    fact855, fact856, fact857, fact858, fact829⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises967 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) = (fun i ↦ (671104000 :
    Nat).testBit i.val) :=
  Core.mk_realises 671104000 (dec_false fact827) (dec_false fact828) (dec_false fact831) (dec_false
    fact832) (dec_false fact833) (dec_false fact834) (dec_false fact835) (dec_false fact830)
    (dec_false fact836) (dec_false fact837) (dec_true fact838) (dec_true fact839) (dec_true
    fact841) (dec_true fact842) (dec_false fact843) (dec_false fact844) (dec_false fact845)
    (dec_false fact846) (dec_false fact847) (dec_false fact848) (dec_false fact849) (dec_false
    fact850) (dec_false fact851) (dec_false fact852) (dec_false fact854) (dec_false fact855)
    (dec_false fact856) (dec_true fact857) (dec_false fact858) (dec_true fact829)

/-- Existence of the indicated topological profile. -/
theorem existsRow967 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104000 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))), inferInstance, realises967⟩
-- 110000000011110000000000000101: uniform-cone(cofinite-nat-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness969 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))) := ⟨fact860, fact861,
    fact863, fact865, fact867, fact792, fact794, fact787, fact796, fact798, fact801, fact800,
    fact840, fact805, fact807, fact868, fact869, fact870, fact871, fact873, fact877, fact878,
    fact879, fact880, fact876, fact875, fact885, fact823, fact825, fact785⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises969 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)) = (fun i ↦ (671104003 : Nat).testBit i.val) :=
  Core.mk_realises 671104003 (dec_true fact860) (dec_true fact861) (dec_false fact863) (dec_false
    fact865) (dec_false fact867) (dec_false fact792) (dec_false fact794) (dec_false fact787)
    (dec_false fact796) (dec_false fact798) (dec_true fact801) (dec_true fact800) (dec_true
    fact840) (dec_true fact805) (dec_false fact807) (dec_false fact868) (dec_false fact869)
    (dec_false fact870) (dec_false fact871) (dec_false fact873) (dec_false fact877) (dec_false
    fact878) (dec_false fact879) (dec_false fact880) (dec_false fact876) (dec_false fact875)
    (dec_false fact885) (dec_true fact823) (dec_false fact825) (dec_true fact785)

/-- Existence of the indicated topological profile. -/
theorem existsRow969 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104003 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain)), inferInstance, realises969⟩
-- 000001111000011000000000000101: sum(real-line, indiscrete-loop-blowup(compact-uncountable-star))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness988 : (¬(T0Space ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(T1Space ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(T2Space ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(T25Space ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (RegularSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (CompletelyRegularSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (NormalSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (CompletelyNormalSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(PerfectlyNormalSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(PreconnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (LocallyConnectedSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (LocallyPathConnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(TotallySeparatedSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(ZeroDimensionalSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(DiscreteTopology ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(CompactSpace ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))))) ∧ (ParacompactSpace ((ℝ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) :=
    ⟨fact891, fact893, fact899, fact901, fact903, fact908, fact912, fact916, fact918, fact921,
    fact923, fact924, fact925, fact928, fact929, fact930, fact931, fact932, fact933, fact935,
    fact937, fact939, fact941, fact943, fact945, fact947, fact949, fact954, fact955, fact958⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises988 : Core.studyRow ((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) = (fun i ↦ (671113696 : Nat).testBit i.val) :=
  Core.mk_realises 671113696 (dec_false fact891) (dec_false fact893) (dec_false fact899) (dec_false
    fact901) (dec_false fact903) (dec_true fact908) (dec_true fact912) (dec_true fact916) (dec_true
    fact918) (dec_false fact921) (dec_false fact923) (dec_false fact924) (dec_false fact925)
    (dec_true fact928) (dec_true fact929) (dec_false fact930) (dec_false fact931) (dec_false
    fact932) (dec_false fact933) (dec_false fact935) (dec_false fact937) (dec_false fact939)
    (dec_false fact941) (dec_false fact943) (dec_false fact945) (dec_false fact947) (dec_false
    fact949) (dec_true fact954) (dec_false fact955) (dec_true fact958)

/-- Existence of the indicated topological profile. -/
theorem existsRow988 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113696 : Nat).testBit i.val) :=
  ⟨((ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))),
    inferInstance, realises988⟩
-- 000001111011011000000000000101: indiscrete-tail-blowup( wedge( compact-uncountable-star,
--   real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness998 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) := ⟨fact960, fact961, fact967, fact968,
    fact969, fact971, fact973, fact975, fact977, fact979, fact982, fact965, fact966, fact984,
    fact986, fact987, fact988, fact989, fact990, fact991, fact992, fact993, fact994, fact995,
    fact996, fact997, fact998, fact1000, fact1002, fact1004⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises998 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) = (fun i ↦
    (671116768 : Nat).testBit i.val) :=
  Core.mk_realises 671116768 (dec_false fact960) (dec_false fact961) (dec_false fact967) (dec_false
    fact968) (dec_false fact969) (dec_true fact971) (dec_true fact973) (dec_true fact975) (dec_true
    fact977) (dec_false fact979) (dec_true fact982) (dec_true fact965) (dec_false fact966)
    (dec_true fact984) (dec_true fact986) (dec_false fact987) (dec_false fact988) (dec_false
    fact989) (dec_false fact990) (dec_false fact991) (dec_false fact992) (dec_false fact993)
    (dec_false fact994) (dec_false fact995) (dec_false fact996) (dec_false fact997) (dec_false
    fact998) (dec_true fact1000) (dec_false fact1002) (dec_true fact1004)

/-- Existence of the indicated topological profile. -/
theorem existsRow998 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116768 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))), inferInstance, realises998⟩
-- 000000000011111000000000000101: indiscrete-loop-blowup(cofinite-real-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1000 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain))) := ⟨fact1005,
    fact1006, fact1009, fact1010, fact1011, fact1012, fact1013, fact1008, fact1014, fact1015,
    fact1016, fact1017, fact1018, fact1019, fact1020, fact1021, fact1022, fact1023, fact1024,
    fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031, fact1032, fact1033,
    fact1034, fact1007⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1000 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)) = (fun i ↦ (671120384 : Nat).testBit i.val) :=
  Core.mk_realises 671120384 (dec_false fact1005) (dec_false fact1006) (dec_false fact1009)
    (dec_false fact1010) (dec_false fact1011) (dec_false fact1012) (dec_false fact1013) (dec_false
    fact1008) (dec_false fact1014) (dec_false fact1015) (dec_true fact1016) (dec_true fact1017)
    (dec_true fact1018) (dec_true fact1019) (dec_true fact1020) (dec_false fact1021) (dec_false
    fact1022) (dec_false fact1023) (dec_false fact1024) (dec_false fact1025) (dec_false fact1026)
    (dec_false fact1027) (dec_false fact1028) (dec_false fact1029) (dec_false fact1030) (dec_false
    fact1031) (dec_false fact1032) (dec_true fact1033) (dec_false fact1034) (dec_true fact1007)

/-- Existence of the indicated topological profile. -/
theorem existsRow1000 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120384 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CofiniteRealChain)), inferInstance,
    realises1000⟩
-- 000001111011111000000000000101: indiscrete-loop-blowup( wedge( compact-uncountable-star,
--   real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1008 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) := ⟨fact1035, fact1036, fact1039, fact1040,
    fact1041, fact1042, fact1043, fact1044, fact1045, fact1046, fact1047, fact1048, fact1050,
    fact1051, fact1037, fact1038, fact1052, fact1053, fact1054, fact1055, fact1056, fact1057,
    fact1058, fact1059, fact1060, fact1061, fact1062, fact1063, fact1064, fact1065⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1008 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) = (fun i ↦
    (671120864 : Nat).testBit i.val) :=
  Core.mk_realises 671120864 (dec_false fact1035) (dec_false fact1036) (dec_false fact1039)
    (dec_false fact1040) (dec_false fact1041) (dec_true fact1042) (dec_true fact1043) (dec_true
    fact1044) (dec_true fact1045) (dec_false fact1046) (dec_true fact1047) (dec_true fact1048)
    (dec_true fact1050) (dec_true fact1051) (dec_true fact1037) (dec_false fact1038) (dec_false
    fact1052) (dec_false fact1053) (dec_false fact1054) (dec_false fact1055) (dec_false fact1056)
    (dec_false fact1057) (dec_false fact1058) (dec_false fact1059) (dec_false fact1060) (dec_false
    fact1061) (dec_false fact1062) (dec_true fact1063) (dec_false fact1064) (dec_true fact1065)

/-- Existence of the indicated topological profile. -/
theorem existsRow1008 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120864 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))), inferInstance, realises1008⟩
-- 110000000000011100000000000101: sum(cofinite-real-chain, cofinite-real-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1012 : (T0Space ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) ∧ (T1Space ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(T2Space ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T25Space ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(RegularSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(NormalSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(CompactSpace
    ((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)))) ∧
    (ParacompactSpace ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain))) := ⟨fact1066, fact1067, fact1068, fact1069, fact1070,
    fact1071, fact1072, fact1073, fact1074, fact1075, fact1077, fact1078, fact1079, fact1080,
    fact1081, fact1082, fact1083, fact1085, fact1086, fact1084, fact1087, fact1088, fact1089,
    fact1090, fact1091, fact1092, fact1093, fact1094, fact1095, fact1096⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1012 : Core.studyRow ((TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)) = (fun i ↦ (671145987 : Nat).testBit i.val) :=
  Core.mk_realises 671145987 (dec_true fact1066) (dec_true fact1067) (dec_false fact1068)
    (dec_false fact1069) (dec_false fact1070) (dec_false fact1071) (dec_false fact1072) (dec_false
    fact1073) (dec_false fact1074) (dec_false fact1075) (dec_false fact1077) (dec_false fact1078)
    (dec_false fact1079) (dec_true fact1080) (dec_true fact1081) (dec_true fact1082) (dec_false
    fact1083) (dec_false fact1085) (dec_false fact1086) (dec_false fact1084) (dec_false fact1087)
    (dec_false fact1088) (dec_false fact1089) (dec_false fact1090) (dec_false fact1091) (dec_false
    fact1092) (dec_false fact1093) (dec_true fact1094) (dec_false fact1095) (dec_true fact1096)

/-- Existence of the indicated topological profile. -/
theorem existsRow1012 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671145987 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteRealChain) ⊕ (TopologyByExample.CofiniteRealChain)), inferInstance,
    realises1012⟩
-- 000001111000011100000000000101: sum(double-pointed-reals, compact-uncountable-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1019 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (RegularSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (CompletelyRegularSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (CompletelyNormalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (LocallyPathConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(ZeroDimensionalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (¬(CompactSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (ParacompactSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) := ⟨fact1097, fact1098,
    fact1099, fact1100, fact1101, fact1102, fact1103, fact1104, fact1105, fact1106, fact1108,
    fact1109, fact1110, fact1111, fact1112, fact1113, fact1114, fact1116, fact1117, fact1121,
    fact1123, fact1125, fact1127, fact1129, fact1130, fact1131, fact1133, fact1134, fact1135,
    fact1136⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1019 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)) = (fun i ↦ (671146464 : Nat).testBit i.val) :=
  Core.mk_realises 671146464 (dec_false fact1097) (dec_false fact1098) (dec_false fact1099)
    (dec_false fact1100) (dec_false fact1101) (dec_true fact1102) (dec_true fact1103) (dec_true
    fact1104) (dec_true fact1105) (dec_false fact1106) (dec_false fact1108) (dec_false fact1109)
    (dec_false fact1110) (dec_true fact1111) (dec_true fact1112) (dec_true fact1113) (dec_false
    fact1114) (dec_false fact1116) (dec_false fact1117) (dec_false fact1121) (dec_false fact1123)
    (dec_false fact1125) (dec_false fact1127) (dec_false fact1129) (dec_false fact1130) (dec_false
    fact1131) (dec_false fact1133) (dec_true fact1134) (dec_false fact1135) (dec_true fact1136)

/-- Existence of the indicated topological profile. -/
theorem existsRow1019 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146464 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)), inferInstance,
    realises1019⟩
-- 111111111000011100000000000101: sum(compact-uncountable-star, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1020 : (T0Space ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (T1Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (T2Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (T25Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (ℝ))) ∧ (RegularSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (NormalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) ∧ (¬(CompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)))) ∧ (ParacompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ))) := ⟨fact1138, fact1139, fact1140, fact1142,
    fact1144, fact1145, fact1146, fact1147, fact1148, fact1149, fact1150, fact1151, fact1152,
    fact1153, fact1154, fact1155, fact1156, fact1158, fact1159, fact1157, fact1160, fact1161,
    fact1162, fact1163, fact1164, fact1165, fact1166, fact1167, fact1168, fact1169⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1020 : Core.studyRow ((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)) = (fun i ↦
    (671146495 : Nat).testBit i.val) :=
  Core.mk_realises 671146495 (dec_true fact1138) (dec_true fact1139) (dec_true fact1140) (dec_true
    fact1142) (dec_true fact1144) (dec_true fact1145) (dec_true fact1146) (dec_true fact1147)
    (dec_true fact1148) (dec_false fact1149) (dec_false fact1150) (dec_false fact1151) (dec_false
    fact1152) (dec_true fact1153) (dec_true fact1154) (dec_true fact1155) (dec_false fact1156)
    (dec_false fact1158) (dec_false fact1159) (dec_false fact1157) (dec_false fact1160) (dec_false
    fact1161) (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165)
    (dec_false fact1166) (dec_true fact1167) (dec_false fact1168) (dec_true fact1169)

/-- Existence of the indicated topological profile. -/
theorem existsRow1020 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146495 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompactUncountableStar) ⊕ (ℝ)), inferInstance, realises1020⟩
-- 000000000011111100000000000101: product(cofinite-reals, double-pointed-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1026 : (¬(T0Space ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T1Space
    ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((CofiniteTopology ℝ) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(RegularSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace
    ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((CofiniteTopology ℝ)
    × (ℝ × WithTopology Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℝ)
    × (ℝ × WithTopology Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) × (ℝ
    × WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology
    Bool ⊤))) ∧ (LocallyPathConnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) × (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology
    Bool ⊤))) ∧ (¬(CompactSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)))) ∧
    (ParacompactSpace ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤))) := ⟨fact1170, fact1171,
    fact1172, fact1173, fact1174, fact1175, fact1176, fact1177, fact1178, fact1179, fact1180,
    fact1181, fact1182, fact1183, fact1184, fact1185, fact1186, fact1187, fact1188, fact1189,
    fact1190, fact1191, fact1192, fact1193, fact1194, fact1195, fact1196, fact1197, fact1198,
    fact1199⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1026 : Core.studyRow ((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)) = (fun i ↦
    (671153152 : Nat).testBit i.val) :=
  Core.mk_realises 671153152 (dec_false fact1170) (dec_false fact1171) (dec_false fact1172)
    (dec_false fact1173) (dec_false fact1174) (dec_false fact1175) (dec_false fact1176) (dec_false
    fact1177) (dec_false fact1178) (dec_false fact1179) (dec_true fact1180) (dec_true fact1181)
    (dec_true fact1182) (dec_true fact1183) (dec_true fact1184) (dec_true fact1185) (dec_false
    fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false fact1189) (dec_false fact1190)
    (dec_false fact1191) (dec_false fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false
    fact1195) (dec_false fact1196) (dec_true fact1197) (dec_false fact1198) (dec_true fact1199)

/-- Existence of the indicated topological profile. -/
theorem existsRow1026 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153152 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)), inferInstance, realises1026⟩
-- 110000000011111100000000000101: uniform-cone(cofinite-real-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1028 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain))) := ⟨fact1200, fact1201,
    fact1202, fact1203, fact1204, fact1205, fact1206, fact1207, fact1208, fact1209, fact1211,
    fact1210, fact1212, fact1213, fact1214, fact1215, fact1216, fact1217, fact1218, fact1221,
    fact1222, fact1223, fact1224, fact1225, fact1220, fact1219, fact1226, fact1227, fact1228,
    fact1229⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1028 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)) = (fun i ↦ (671153155 : Nat).testBit i.val) :=
  Core.mk_realises 671153155 (dec_true fact1200) (dec_true fact1201) (dec_false fact1202)
    (dec_false fact1203) (dec_false fact1204) (dec_false fact1205) (dec_false fact1206) (dec_false
    fact1207) (dec_false fact1208) (dec_false fact1209) (dec_true fact1211) (dec_true fact1210)
    (dec_true fact1212) (dec_true fact1213) (dec_true fact1214) (dec_true fact1215) (dec_false
    fact1216) (dec_false fact1217) (dec_false fact1218) (dec_false fact1221) (dec_false fact1222)
    (dec_false fact1223) (dec_false fact1224) (dec_false fact1225) (dec_false fact1220) (dec_false
    fact1219) (dec_false fact1226) (dec_true fact1227) (dec_false fact1228) (dec_true fact1229)

/-- Existence of the indicated topological profile. -/
theorem existsRow1028 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153155 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.CofiniteRealChain)), inferInstance,
    realises1028⟩
-- 000001111011111100000000000101: product( wedge( compact-uncountable-star, real-line),
--   indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1035 : (¬(T0Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T1Space
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (RegularSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧ (NormalSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧ (PreconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤))) := ⟨fact1232, fact1233, fact1234, fact1235, fact1236, fact1237,
    fact1238, fact1240, fact1241, fact1242, fact1243, fact1244, fact1245, fact1246, fact1247,
    fact1249, fact1252, fact1253, fact1257, fact1258, fact1259, fact1260, fact1262, fact1263,
    fact1264, fact1265, fact1266, fact1267, fact1268, fact1269⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1035 : Core.studyRow ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)) = (fun i ↦ (671153632 :
    Nat).testBit i.val) :=
  Core.mk_realises 671153632 (dec_false fact1232) (dec_false fact1233) (dec_false fact1234)
    (dec_false fact1235) (dec_false fact1236) (dec_true fact1237) (dec_true fact1238) (dec_true
    fact1240) (dec_true fact1241) (dec_false fact1242) (dec_true fact1243) (dec_true fact1244)
    (dec_true fact1245) (dec_true fact1246) (dec_true fact1247) (dec_true fact1249) (dec_false
    fact1252) (dec_false fact1253) (dec_false fact1257) (dec_false fact1258) (dec_false fact1259)
    (dec_false fact1260) (dec_false fact1262) (dec_false fact1263) (dec_false fact1264) (dec_false
    fact1265) (dec_false fact1266) (dec_true fact1267) (dec_false fact1268) (dec_true fact1269)

/-- Existence of the indicated topological profile. -/
theorem existsRow1035 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153632 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)) ×
    (WithTopology (ℝ) ⊤)), inferInstance, realises1035⟩
-- 111111111011111100000000000101: wedge(compact-uncountable-star, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1036 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ))) := ⟨fact1270, fact1271, fact1272, fact1273,
    fact1274, fact970, fact972, fact974, fact976, fact978, fact981, fact964, fact1049, fact983,
    fact985, fact1248, fact1276, fact1277, fact1256, fact1278, fact1279, fact1280, fact1261,
    fact1281, fact1250, fact1282, fact1283, fact999, fact1001, fact1003⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1036 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) = (fun i ↦ (671153663 : Nat).testBit i.val) :=
  Core.mk_realises 671153663 (dec_true fact1270) (dec_true fact1271) (dec_true fact1272) (dec_true
    fact1273) (dec_true fact1274) (dec_true fact970) (dec_true fact972) (dec_true fact974)
    (dec_true fact976) (dec_false fact978) (dec_true fact981) (dec_true fact964) (dec_true
    fact1049) (dec_true fact983) (dec_true fact985) (dec_true fact1248) (dec_false fact1276)
    (dec_false fact1277) (dec_false fact1256) (dec_false fact1278) (dec_false fact1279) (dec_false
    fact1280) (dec_false fact1261) (dec_false fact1281) (dec_false fact1250) (dec_false fact1282)
    (dec_false fact1283) (dec_true fact999) (dec_false fact1001) (dec_true fact1003)

/-- Existence of the indicated topological profile. -/
theorem existsRow1036 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153663 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ)),
    inferInstance, realises1036⟩
-- 100000000010000011000000000101: wedge( sierpinski-space, wedge( opc-rationals,
--   collapsed-erdos-dispersion-space))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02
