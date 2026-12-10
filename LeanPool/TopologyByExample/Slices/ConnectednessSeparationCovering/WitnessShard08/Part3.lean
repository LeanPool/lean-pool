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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedCorkscrewBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedPlankBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterNonUrysohnBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneDispersionSpaces
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterTychonoffPlankBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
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
import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles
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
import LeanPool.TopologyByExample.Theorems.DomainTheorySeedValues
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
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OrdinalRayArcs
import LeanPool.TopologyByExample.Theorems.OriginsMetacompact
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
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : T2Space (sp66) :=
  propLogic4 _ _ fact1579 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : T25Space (sp66) :=
  propLogic105 _ _ fact1994 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic105 _ _ fact1993 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : RegularSpace (sp66) :=
  propLogic105 _ _ fact1641 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : CompletelyRegularSpace (sp66) :=
  propLogic4 _ _ fact1640 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ParacompactSpace (sp66) :=
  propLogic14 _ _ fact1633 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : NormalSpace (sp66) :=
  propLogic5 _ _ _ fact2269 fact2264 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic32 _ _ fact1600 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic32 _ _ fact1605 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : PreconnectedSpace (sp66) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : TopologyByExample.TotallyPathDisconnectedSpace (sp66) :=
  propLogic4 _ _ fact1599 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  have _h4623 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic24 _ _ fact1579 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact2276 : ¬(Subsingleton (sp66)) :=
  propLogic1 _ _ fact2275 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  propLogic2 _ _ _ fact2274 fact2276 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact2277 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(LocallyConnectedSpace (sp66)) :=
  propLogic32 _ _ fact1652 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic1 _ _ fact2279 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact2280 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact2275 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

private theorem fact2283 : ¬(CountablyCompactSpace TopologyByExample.KnasterTychonoffPlankBouquet)
    :=
  propLogic7 _ _ _ fact1633 fact1631 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact2284 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic171 _ _ _ _ fact1640 fact1925 fact2283 (fun _ _ _ ↦
    «conditional_rule.pseudocompact-countably-paracompact-countably-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact2285 : ¬(TopologyByExample.PseudocompactSpace (sp66)) :=
  propLogic32 _ _ fact2284 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  propLogic1 _ _ fact2285 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp66)))

private theorem fact2287 : ¬(WeaklyLocallyCompactSpace (sp66)) :=
  propLogic32 _ _ fact1631 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(DiscreteTopology (sp66)) :=
  propLogic0 _ _ fact2287 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic9 _ _ _ fact2273 fact2288 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic1 _ _ fact2289 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp66)))

private theorem fact2291 : ¬(IndiscreteTopology (sp66)) :=
  propLogic0 _ _ fact2272 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic9 _ _ _ fact2273 fact2291 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic241 _ _ _ _ _ fact2270 fact2269 fact2273 fact2286 (fun _ _ _ _ ↦
    «conditional_rule.normal-paracompact-connected-scattered-implies-strongly-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic0 _ _ fact2272 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic0 _ _ fact2294 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic18 _ _ fact1627 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(CompactSpace (sp66)) :=
  propLogic13 _ _ fact1631 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : T0Space (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact122 fact1302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : T1Space (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact110 fact1299
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : T2Space (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact108 fact1298
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : T25Space (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact133 fact1311
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : TopologyByExample.FunctionallyHausdorffSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact120 fact1310
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : RegularSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact129 fact1314
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : CompletelyRegularSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact112 fact1309
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : NormalSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact109 fact1307
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : CompletelyNormalSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact106 fact1306
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1301 fact1319
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : PreconnectedSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact113 fact1323
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1301 fact1329
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h4700 : Nontrivial TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1333
  propLogic69 _ _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact113 fact1323 Shared02.fact124
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact2314 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : TopologyByExample.TotallyPathDisconnectedSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact93 fact1337
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(DiscreteTopology (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1301 fact1752 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact115 fact1348
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(CompactSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ParacompactSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1301 Shared02.fact107 fact1346
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : T0Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact1015 Shared02.fact261 («conditional_rule.sum-t0» (X := (sp44)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : T1Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact1016 Shared02.fact274 («conditional_rule.sum-t1» (X := (sp44)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : T2Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact1012 Shared02.fact273 («conditional_rule.sum-t2» (X := (sp44)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : T25Space (sp39) :=
  propLogic138 _ _ _ Shared02.fact1019 Shared02.fact279 («conditional_rule.sum-urysohn» (X :=
    (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : TopologyByExample.FunctionallyHausdorffSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1004 Shared02.fact262
    («conditional_rule.sum-functionally-hausdorff» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : RegularSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1014 Shared03.fact703 («conditional_rule.sum-regular» (X :=
    (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : CompletelyRegularSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact995 Shared03.fact679 («conditional_rule.sum-completely-regular»
    (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : NormalSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1013 Shared02.fact268 («conditional_rule.sum-normal» (X :=
    (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic100 _ _ _ Shared02.fact989 («conditional_rule.sum-completely-normal» (X := (sp44)) (Y :=
    (ℕ)))

private theorem condition2337 : Nonempty TopologyByExample.LexicographicHilbertCube := by
  have h4748 : Nonempty TopologyByExample.LexicographicHilbertCube := inferInstance
  exact h4748

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(PerfectlyNormalSpace (sp44)) :=
  have _h4749 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic28 _ _ Shared02.fact984 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic100 _ _ _ fact2338 («conditional_rule.sum-perfectly-normal» (X := (sp44)) (Y := (ℕ)))

private theorem condition2340 : Nonempty (sp44) := by
  have h4754 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  let : Nonempty TopologyByExample.LexicographicHilbertCube := h4754
  have h4755 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  let : Nonempty TopologyByExample.LexicographicHilbertCube := h4755
  have h4753 : Nonempty (sp44) := inferInstance
  exact h4753

private theorem condition2341 : Nonempty ℕ := by
  have h4758 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h4758
  have h4757 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h4758
    exact (inferInstance))
  exact h4757

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(PreconnectedSpace (sp39)) :=
  have _h4756 : Nonempty (sp44) := condition2340
  have _h4759 : Nonempty ℕ := condition2341
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h4762 : Nonempty (sp44) := condition2340
  have _h4763 : Nonempty ℕ := condition2341
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact2343 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : LocallyConnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1011 Shared02.fact265 («conditional_rule.sum-locally-connected»
    (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(LocallyPathConnectedSpace TopologyByExample.LexicographicHilbertCube)
    :=
  propLogic7 _ _ _ Shared02.fact970 Shared02.fact988 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(LocallyPathConnectedSpace (sp44)) :=
  have _h4773 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4774 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2346 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact2347 («conditional_rule.sum-locally-path-connected» (X := (sp44)) (Y :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact2347 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact2349 («conditional_rule.sum-locally-arc-connected» (X := (sp44)) (Y :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact2342 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

private theorem fact2352 : ¬(TopologyByExample.HasCountableDispersionSet (sp39)) :=
  propLogic100 _ _ _ Shared02.fact1009 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact2352 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h4788 : Nonempty (sp44) := condition2340
  have _h4789 : Nonempty ℕ := condition2341
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1017 Shared02.fact277
    («conditional_rule.sum-totally-path-disconnected» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TotallyDisconnectedSpace (sp44)) :=
  have _h4795 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4796 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ Shared02.fact1007 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic100 _ _ _ fact2356 («conditional_rule.sum-totally-disconnected» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TotallySeparatedSpace TopologyByExample.LexicographicHilbertCube) :=
  propLogic1 _ _ Shared02.fact1007 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TotallySeparatedSpace (sp44)) :=
  have _h4803 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4804 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2358 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic100 _ _ _ fact2359 («conditional_rule.sum-totally-separated» (X := (sp44)) (Y := (ℕ)))

private theorem fact2361 : ¬(IndiscreteTopology TopologyByExample.LexicographicHilbertCube) :=
  propLogic1 _ _ Shared02.fact974 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X
    := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(ZeroDimensionalSpace TopologyByExample.LexicographicHilbertCube) :=
  propLogic9 _ _ _ Shared02.fact996 fact2361 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(ZeroDimensionalSpace (sp44)) :=
  have _h4813 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4814 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2362 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic100 _ _ _ fact2363 («conditional_rule.sum-zero-dimensional» (X := (sp44)) (Y := (ℕ)))

private theorem fact2365 : ¬(TopologicalSpace.SeparableSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic1 _ _ Shared02.fact973 (fun _ ↦
    «conditional_rule.separable-implies-countable-chain-condition» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

private theorem fact2366 : ¬(Countable TopologyByExample.LexicographicHilbertCube) :=
  propLogic0 _ _ fact2365 (fun _ ↦ «conditional_rule.countable-implies-separable» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic242 _ _ _ _ _ Shared02.fact979 Shared02.fact991 Shared02.fact985 fact2366 (fun _ _ _ _ ↦
    «conditional_rule.compact-t2-scattered-first-countable-implies-countable» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  have _h4825 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4826 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2367 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic100 _ _ _ fact2368 («conditional_rule.sum-scattered» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(DiscreteTopology (sp44)) :=
  have _h4831 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic28 _ _ Shared02.fact988 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(DiscreteTopology (sp39)) :=
  propLogic100 _ _ _ fact2370 («conditional_rule.sum-discrete» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  have _h4836 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4837 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ Shared02.fact987 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic100 _ _ _ fact2372 («conditional_rule.sum-metrizable» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic0 _ _ Shared02.fact987 (fun _ ↦
    «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  have _h4844 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4845 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2374 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic100 _ _ _ fact2375 («conditional_rule.sum-completely-metrizable» (X := (sp44)) (Y :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic138 _ _ _ Shared02.fact1001 Shared03.fact688
    («conditional_rule.sum-countably-metacompact» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(CompactSpace (sp39)) :=
  propLogic97 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (sp44)) (Y := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ParacompactSpace TopologyByExample.LexicographicHilbertCube :=
  propLogic4 _ _ Shared02.fact979 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ParacompactSpace (sp44) :=
  propLogic101 _ _ _ Shared02.fact979 fact2379 («conditional_rule.product-compact-paracompact» (X
    := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ParacompactSpace (sp39) :=
  propLogic138 _ _ _ fact2380 Shared03.fact699 («conditional_rule.sum-paracompact» (X := (sp44)) (Y
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : T0Space (sp75) :=
  propLogic137 _ _ _ Shared02.fact261 Shared02.fact1002 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : T1Space (sp75) :=
  propLogic137 _ _ _ Shared02.fact274 Shared02.fact971 («conditional_rule.sum-t1» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : T2Space (sp75) :=
  propLogic137 _ _ _ Shared02.fact273 Shared02.fact991 («conditional_rule.sum-t2» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : T25Space (sp75) :=
  propLogic137 _ _ _ Shared02.fact279 Shared02.fact1018 («conditional_rule.sum-urysohn» (X := (ℕ))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : TopologyByExample.FunctionallyHausdorffSpace (sp75) :=
  propLogic137 _ _ _ Shared02.fact262 Shared02.fact1003
    («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : RegularSpace (sp75) :=
  propLogic137 _ _ _ Shared03.fact703 Shared02.fact993 («conditional_rule.sum-regular» (X := (ℕ))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : CompletelyRegularSpace (sp75) :=
  propLogic137 _ _ _ Shared03.fact679 Shared02.fact994 («conditional_rule.sum-completely-regular»
    (X := (ℕ)) (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : NormalSpace (sp75) :=
  propLogic137 _ _ _ Shared02.fact268 Shared00.fact609 («conditional_rule.sum-normal» (X := (ℕ)) (Y
    := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : CompletelyNormalSpace (sp75) :=
  propLogic137 _ _ _ Shared02.fact250 Shared00.fact590 («conditional_rule.sum-completely-normal» (X
    := (ℕ)) (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(PerfectlyNormalSpace (sp75)) :=
  propLogic93 _ _ _ Shared02.fact984 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(PreconnectedSpace (sp75)) :=
  have _h4879 : Nonempty ℕ := condition2341
  have _h4880 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  have _h4883 : Nonempty ℕ := condition2341
  have _h4884 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact2393 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : LocallyConnectedSpace (sp75) :=
  propLogic137 _ _ _ Shared02.fact265 Shared02.fact972 («conditional_rule.sum-locally-connected» (X
    := (ℕ)) (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(LocallyPathConnectedSpace (sp75)) :=
  propLogic93 _ _ _ fact2346 («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic0 _ _ fact2346 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic93 _ _ _ fact2397 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact2392 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic8 _ _ _ fact2395 fact2393 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h4901 : Nonempty ℕ := condition2341
  have _h4902 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : TopologyByExample.TotallyPathDisconnectedSpace (sp75) :=
  propLogic137 _ _ _ Shared02.fact277 Shared02.fact970
    («conditional_rule.sum-totally-path-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic93 _ _ _ Shared02.fact1007 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic93 _ _ _ fact2358 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(ZeroDimensionalSpace (sp75)) :=
  propLogic93 _ _ _ fact2362 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic93 _ _ _ fact2367 («conditional_rule.sum-scattered» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(DiscreteTopology (sp75)) :=
  propLogic93 _ _ _ Shared02.fact988 («conditional_rule.sum-discrete» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic93 _ _ _ Shared02.fact987 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic93 _ _ _ fact2374 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic137 _ _ _ Shared03.fact688 Shared02.fact1000
    («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(CompactSpace (sp75)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ParacompactSpace (sp75) :=
  propLogic137 _ _ _ Shared03.fact699 fact2379 («conditional_rule.sum-paracompact» (X := (ℕ)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : T0Space (sp49) :=
  propLogic49 _ _ _ Shared02.fact1002 Shared02.fact122 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : T1Space (sp49) :=
  propLogic49 _ _ _ Shared02.fact971 Shared02.fact110 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : T2Space (sp49) :=
  propLogic49 _ _ _ Shared02.fact991 Shared02.fact108 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : T25Space (sp49) :=
  propLogic49 _ _ _ Shared02.fact1018 Shared02.fact133 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : TopologyByExample.FunctionallyHausdorffSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact1003 Shared02.fact120 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : RegularSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact993 Shared02.fact129 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : CompletelyRegularSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact994 Shared02.fact112 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ParacompactSpace (sp49) :=
  propLogic101 _ _ _ Shared02.fact979 Shared02.fact107
    («conditional_rule.product-compact-paracompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : NormalSpace (sp49) :=
  propLogic5 _ _ _ fact2420 fact2415 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp49)))

private theorem fact2422 : FirstCountableTopology TopologyByExample.BernsteinPlane.carrier :=
  propLogic3 _ _ Shared02.fact116 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic243 _ _ _ _ _ _ _ _ _ Shared02.fact984 Shared02.fact110 fact2422 Shared02.fact118
    («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem condition2424 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h4949 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h4949

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(PerfectlyNormalSpace (sp49)) :=
  have _h4950 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic28 _ _ Shared02.fact984 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : PreconnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact996 Shared02.fact113 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h4955 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4956 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact98 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact2427 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : LocallyConnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact972 Shared02.fact123 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(LocallyPathConnectedSpace (sp49)) :=
  have _h4963 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4964 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact127 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact2430 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic194 _ _ _ Shared02.fact976 Shared02.fact97
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact2432 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h4973 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4974 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact130 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : TopologyByExample.TotallyPathDisconnectedSpace (sp49) :=
  propLogic49 _ _ _ Shared02.fact970 Shared02.fact93 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TotallyDisconnectedSpace (sp49)) :=
  have _h4979 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4980 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact131 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TotallySeparatedSpace (sp49)) :=
  have _h4983 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4984 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact132 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(ZeroDimensionalSpace (sp49)) :=
  have _h4987 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4988 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact135 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  have _h4991 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4992 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact117 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(DiscreteTopology (sp49)) :=
  have _h4995 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic28 _ _ Shared02.fact988 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  have _h4998 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h4999 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic68 _ _ _ Shared02.fact987 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  have _h5002 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5003 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact103 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic95 _ _ _ _ _ Shared02.fact979 Shared02.fact115
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(CompactSpace (sp49)) :=
  have _h5008 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5009 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2424
  propLogic93 _ _ _ Shared02.fact102 («conditional_rule.product-compact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : T0Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact122 Shared02.fact1002
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : T1Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact110 Shared02.fact971
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : T2Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact108 Shared02.fact991
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : T25Space (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact133 Shared02.fact1018
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : TopologyByExample.FunctionallyHausdorffSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact120 Shared02.fact1003
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : RegularSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact129 Shared02.fact993
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : CompletelyRegularSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact112 Shared02.fact994
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : NormalSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact109 Shared00.fact609
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : CompletelyNormalSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact106 Shared00.fact590
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact984
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : PreconnectedSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact113 Shared02.fact996
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : LocallyConnectedSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact123 Shared02.fact972
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

private theorem condition2461 : Nontrivial TopologyByExample.LexicographicHilbertCube := by
  have h5044 : Nontrivial TopologyByExample.LexicographicHilbertCube := inferInstance
  exact h5044

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h5045 : Nontrivial TopologyByExample.LexicographicHilbertCube := condition2461
  propLogic69 _ _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact113 Shared02.fact996
    Shared02.fact124 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact2462 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : TopologyByExample.TotallyPathDisconnectedSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact93 Shared02.fact970
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(DiscreteTopology (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact987
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact115 Shared02.fact1000
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(CompactSpace (sp13)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ParacompactSpace (sp13) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared00.fact602 Shared02.fact107 fact2379
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : T0Space (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1119 Shared00.fact570
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : T1Space (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1105 Shared00.fact551
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : T2Space (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1104 Shared00.fact548
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : T25Space (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1123 Shared00.fact573
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : TopologyByExample.FunctionallyHausdorffSpace (sp47) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1103 Shared00.fact559
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : RegularSpace (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1091 Shared00.fact566
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : CompletelyRegularSpace (sp47) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1092 Shared00.fact553
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : NormalSpace (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1111 Shared00.fact549
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : CompletelyNormalSpace (sp47) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1090 Shared00.fact546
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : PerfectlyNormalSpace (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1096 Shared00.fact545
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : PreconnectedSpace (sp47) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1094 Shared00.fact554
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(LocallyConnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic12 _ _ _ fact2477 fact2492 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic12 _ _ _ fact2477 fact2492 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(DiscreteTopology (sp47)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : TopologicalSpace.MetrizableSpace (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1086 Shared00.fact544
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1098 Shared00.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(CompactSpace (sp47)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ParacompactSpace (sp47) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact561 Shared01.fact1112 Shared00.fact547
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : T0Space (sp58) :=
  propLogic178 _ _ Shared00.fact570 Shared00.fact570 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : T1Space (sp58) :=
  propLogic178 _ _ Shared00.fact551 Shared00.fact551 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : T2Space (sp58) :=
  propLogic178 _ _ Shared00.fact548 Shared00.fact548 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : T25Space (sp58) :=
  propLogic178 _ _ Shared00.fact573 Shared00.fact573 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : TopologyByExample.FunctionallyHausdorffSpace (sp58) :=
  propLogic178 _ _ Shared00.fact559 Shared00.fact559 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : RegularSpace (sp58) :=
  propLogic178 _ _ Shared00.fact566 Shared00.fact566 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : CompletelyRegularSpace (sp58) :=
  propLogic178 _ _ Shared00.fact553 Shared00.fact553 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : NormalSpace (sp58) :=
  propLogic178 _ _ Shared00.fact549 Shared00.fact549 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : CompletelyNormalSpace (sp58) :=
  propLogic178 _ _ Shared00.fact546 Shared00.fact546 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : PerfectlyNormalSpace (sp58) :=
  propLogic178 _ _ Shared00.fact545 Shared00.fact545 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(PreconnectedSpace (sp58)) :=
  have _h5154 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5155 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h5158 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5159 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact2517 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(LocallyConnectedSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact537 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact562 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact563 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic0 _ _ fact2516 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact2522 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h5174 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5175 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : TopologyByExample.TotallyPathDisconnectedSpace (sp58) :=
  propLogic178 _ _ Shared00.fact550 Shared00.fact550
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact571 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact572 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact575 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact568 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(DiscreteTopology (sp58)) :=
  propLogic179 _ _ Shared00.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : TopologicalSpace.MetrizableSpace (sp58) :=
  propLogic178 _ _ Shared00.fact544 Shared00.fact544 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact543 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic178 _ _ Shared00.fact556 Shared00.fact556 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(CompactSpace (sp58)) :=
  propLogic179 _ _ Shared00.fact542 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ParacompactSpace (sp58) :=
  propLogic178 _ _ Shared00.fact547 Shared00.fact547 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : T0Space (sp57) :=
  propLogic133 _ _ Shared00.fact570 Shared00.fact570 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : T1Space (sp57) :=
  propLogic133 _ _ Shared00.fact551 Shared00.fact551 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : T2Space (sp57) :=
  propLogic133 _ _ Shared00.fact548 Shared00.fact548 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : T25Space (sp57) :=
  propLogic133 _ _ Shared00.fact573 Shared00.fact573 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : TopologyByExample.FunctionallyHausdorffSpace (sp57) :=
  propLogic133 _ _ Shared00.fact559 Shared00.fact559 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : RegularSpace (sp57) :=
  propLogic133 _ _ Shared00.fact566 Shared00.fact566 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : CompletelyRegularSpace (sp57) :=
  propLogic133 _ _ Shared00.fact553 Shared00.fact553 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2543 : TopologyByExample.SigmaLocallyFiniteBase
    TopologyByExample.KnasterKuratowskiFan :=
  propLogic4 _ _ Shared00.fact567 (fun _ ↦
    «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2544 : TopologyByExample.SigmaLocallyFiniteBase (sp57) :=
  propLogic133 _ _ fact2543 fact2543 (fun _ _ ↦
    «conditional_rule.product-sigma-locally-finite-base.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : NormalSpace (sp57) :=
  propLogic5 _ _ _ fact2541 fact2544 (fun _ _ ↦
    «conditional_rule.regular-sigma-locally-finite-base-implies-normal» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : TopologicalSpace.MetrizableSpace (sp57) :=
  propLogic133 _ _ Shared00.fact544 Shared00.fact544 (fun _ _ ↦
    «conditional_rule.product-metrizable.forward» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : PerfectlyNormalSpace (sp57) :=
  propLogic4 _ _ fact2546 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : CompletelyNormalSpace (sp57) :=
  propLogic3 _ _ fact2547 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : PreconnectedSpace (sp57) :=
  propLogic133 _ _ Shared00.fact554 Shared00.fact554 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h5228 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5229 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact565 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact2550 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(LocallyConnectedSpace (sp57)) :=
  have _h5234 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5235 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact537 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(LocallyPathConnectedSpace (sp57)) :=
  have _h5238 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5239 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact562 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact2553 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic132 _ _ Shared00.fact539 Shared00.fact539
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact2555 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h5248 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5249 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact569 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : TopologyByExample.TotallyPathDisconnectedSpace (sp57) :=
  propLogic133 _ _ Shared00.fact550 Shared00.fact550 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h5254 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5255 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact571 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h5258 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5259 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact572 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h5262 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5263 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact575 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h5266 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5267 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact568 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(DiscreteTopology (sp57)) :=
  have _h5270 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic28 _ _ Shared00.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h5273 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5274 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact543 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2565 : TopologyByExample.CountablyParacompactSpace (sp57) :=
  propLogic5 _ _ _ fact2541 fact2544 (fun _ _ ↦
    «conditional_rule.regular-sigma-locally-finite-base-implies-countably-paracompact» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic3 _ _ fact2565 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(CompactSpace (sp57)) :=
  have _h5281 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h5282 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic179 _ _ Shared00.fact542 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ParacompactSpace (sp57) :=
  propLogic4 _ _ fact2546 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) :=
  propLogic1 _ _ Shared01.fact316 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : T0Space (sp70) :=
  propLogic14 _ _ Shared00.fact570 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(T1Space (sp70)) :=
  have _h5291 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(T2Space (sp70)) :=
  have _h5294 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(T25Space (sp70)) :=
  have _h5297 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  have _h5300 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(RegularSpace (sp70)) :=
  have _h5303 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(CompletelyRegularSpace (sp70)) :=
  have _h5306 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : NormalSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : CompletelyNormalSpace (sp70) :=
  propLogic14 _ _ Shared00.fact546 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(PerfectlyNormalSpace (sp70)) :=
  have _h5313 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : PreconnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : TopologyByExample.PathPreconnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  have _h5320 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic24 _ _ Shared00.fact550
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic13 _ _ Shared00.fact537 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic13 _ _ Shared00.fact562 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic129 _ _ _ Shared00.fact563 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic62 _ _ Shared00.fact571 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2587 : ¬(Finite TopologyByExample.KnasterKuratowskiFan) :=
  propLogic1 _ _ Shared00.fact542 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2588 : ¬(Finite (sp70)) :=
  propLogic13 _ _ fact2587 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic175 _ _ _ _ fact2571 fact2586 fact2588 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X := (sp70)) (h1 := h1)
    (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : TopologyByExample.StronglyConnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  have _h5339 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(TotallyDisconnectedSpace (sp70)) :=
  have _h5342 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(TotallySeparatedSpace (sp70)) :=
  have _h5345 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h5348 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic13 _ _ Shared00.fact568 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(DiscreteTopology (sp70)) :=
  have _h5353 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  have _h5356 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  have _h5359 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

private theorem fact2599 : TopologyByExample.CountablyParacompactSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic3 _ _ fact2599 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : CompactSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ParacompactSpace (sp70) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact984
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic2 _ _ _ Shared02.fact970 Shared02.fact976 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2604
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LexicographicHilbertCube)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic0 _ _ fact2604 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2606
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LexicographicHilbertCube)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2346
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2397
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2610 : R0Space TopologyByExample.LexicographicHilbertCube :=
  propLogic3 _ _ Shared02.fact971 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

private theorem fact2611 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic10 _ _ _ fact2610 fact2361 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LexicographicHilbertCube) :=
  propLogic11 _ _ _ Shared00.fact609 fact2611 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2612
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact1007
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2358
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2362
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2367
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(DiscreteTopology (sp9)) :=
  propLogic114 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact988
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic73 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact987
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic114 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2374
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact1000 Shared02.fact1031
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : CompactSpace (sp9) :=
  propLogic70 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 Shared02.fact979 Shared02.fact1021
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ParacompactSpace (sp9) :=
  propLogic72 _ _ _ _ _ Shared00.fact602 Shared02.fact1040 fact2379 Shared02.fact1048
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : T0Space (sp1) :=
  propLogic178 _ _ Shared02.fact1015 Shared02.fact1015 («conditional_rule.sum-t0» (X := (sp44)) (Y
    := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : T1Space (sp1) :=
  propLogic178 _ _ Shared02.fact1016 Shared02.fact1016 («conditional_rule.sum-t1» (X := (sp44)) (Y
    := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : T2Space (sp1) :=
  propLogic178 _ _ Shared02.fact1012 Shared02.fact1012 («conditional_rule.sum-t2» (X := (sp44)) (Y
    := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : T25Space (sp1) :=
  propLogic178 _ _ Shared02.fact1019 Shared02.fact1019 («conditional_rule.sum-urysohn» (X :=
    (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : TopologyByExample.FunctionallyHausdorffSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1004 Shared02.fact1004
    («conditional_rule.sum-functionally-hausdorff» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : RegularSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1014 Shared02.fact1014 («conditional_rule.sum-regular» (X :=
    (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : CompletelyRegularSpace (sp1) :=
  propLogic178 _ _ Shared02.fact995 Shared02.fact995 («conditional_rule.sum-completely-regular» (X
    := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : NormalSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1013 Shared02.fact1013 («conditional_rule.sum-normal» (X := (sp44))
    (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic179 _ _ Shared02.fact989 («conditional_rule.sum-completely-normal» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic179 _ _ fact2338 («conditional_rule.sum-perfectly-normal» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(PreconnectedSpace (sp1)) :=
  have _h5432 : Nonempty (sp44) := condition2340
  have _h5433 : Nonempty (sp44) := condition2340
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.PathPreconnectedSpace (sp1)) :=
  have _h5436 : Nonempty (sp44) := condition2340
  have _h5437 : Nonempty (sp44) := condition2340
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic0 _ _ fact2635 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : LocallyConnectedSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1011 Shared02.fact1011 («conditional_rule.sum-locally-connected» (X
    := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic179 _ _ fact2347 («conditional_rule.sum-locally-path-connected» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic179 _ _ fact2349 («conditional_rule.sum-locally-arc-connected» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic0 _ _ fact2634 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp1)))

private theorem fact2641 : ¬(TopologyByExample.HasCountableDispersionSet (sp1)) :=
  propLogic179 _ _ Shared02.fact1009 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact2641 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  have _h5454 : Nonempty (sp44) := condition2340
  have _h5455 : Nonempty (sp44) := condition2340
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : TopologyByExample.TotallyPathDisconnectedSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1017 Shared02.fact1017
    («conditional_rule.sum-totally-path-disconnected» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic179 _ _ fact2356 («conditional_rule.sum-totally-disconnected» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic179 _ _ fact2359 («conditional_rule.sum-totally-separated» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic179 _ _ fact2363 («conditional_rule.sum-zero-dimensional» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic179 _ _ fact2368 («conditional_rule.sum-scattered» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(DiscreteTopology (sp1)) :=
  propLogic179 _ _ fact2370 («conditional_rule.sum-discrete» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic179 _ _ fact2372 («conditional_rule.sum-metrizable» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic179 _ _ fact2375 («conditional_rule.sum-completely-metrizable» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic178 _ _ Shared02.fact1001 Shared02.fact1001
    («conditional_rule.sum-countably-metacompact» (X := (sp44)) (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : CompactSpace (sp1) :=
  propLogic178 _ _ Shared02.fact980 Shared02.fact980 («conditional_rule.sum-compact» (X := (sp44))
    (Y := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ParacompactSpace (sp1) :=
  propLogic178 _ _ fact2380 fact2380 («conditional_rule.sum-paracompact» (X := (sp44)) (Y :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : T0Space (sp45) :=
  propLogic178 _ _ Shared02.fact1002 Shared02.fact1002 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : T1Space (sp45) :=
  propLogic178 _ _ Shared02.fact971 Shared02.fact971 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : T2Space (sp45) :=
  propLogic178 _ _ Shared02.fact991 Shared02.fact991 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : T25Space (sp45) :=
  propLogic178 _ _ Shared02.fact1018 Shared02.fact1018 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : TopologyByExample.FunctionallyHausdorffSpace (sp45) :=
  propLogic178 _ _ Shared02.fact1003 Shared02.fact1003
    («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : RegularSpace (sp45) :=
  propLogic178 _ _ Shared02.fact993 Shared02.fact993 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : CompletelyRegularSpace (sp45) :=
  propLogic178 _ _ Shared02.fact994 Shared02.fact994 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : NormalSpace (sp45) :=
  propLogic178 _ _ Shared00.fact609 Shared00.fact609 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : CompletelyNormalSpace (sp45) :=
  propLogic178 _ _ Shared00.fact590 Shared00.fact590 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic179 _ _ Shared02.fact984 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(PreconnectedSpace (sp45)) :=
  have _h5500 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5501 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h5504 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5505 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact2666 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : LocallyConnectedSpace (sp45) :=
  propLogic178 _ _ Shared02.fact972 Shared02.fact972 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic179 _ _ fact2346 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic179 _ _ fact2397 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2665 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic8 _ _ _ fact2668 fact2666 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h5520 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5521 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : TopologyByExample.TotallyPathDisconnectedSpace (sp45) :=
  propLogic178 _ _ Shared02.fact970 Shared02.fact970
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic179 _ _ Shared02.fact1007 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic179 _ _ fact2358 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic179 _ _ fact2362 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic179 _ _ fact2367 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(DiscreteTopology (sp45)) :=
  propLogic179 _ _ Shared02.fact988 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic179 _ _ Shared02.fact987 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic179 _ _ fact2374 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic178 _ _ Shared02.fact1000 Shared02.fact1000
    («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : CompactSpace (sp45) :=
  propLogic178 _ _ Shared02.fact979 Shared02.fact979 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ParacompactSpace (sp45) :=
  propLogic178 _ _ fact2379 fact2379 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : T0Space (sp72) :=
  propLogic49 _ _ _ Shared02.fact1002 Shared02.fact202 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : T1Space (sp72) :=
  propLogic49 _ _ _ Shared02.fact971 Shared02.fact183 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (CofiniteTopology ℕ)))

private theorem condition2687 : Nonempty (CofiniteTopology ℕ) := by
  have h5552 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h5552
  have h5551 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h5552
    exact (inferInstance))
  exact h5551

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(T2Space (sp72)) :=
  have _h5550 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5553 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(T25Space (sp72)) :=
  have _h5556 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5557 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  have _h5560 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5561 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(RegularSpace (sp72)) :=
  have _h5564 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5565 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(CompletelyRegularSpace (sp72)) :=
  have _h5568 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5569 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(NormalSpace (sp72)) :=
  have _h5572 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(CompletelyNormalSpace (sp72)) :=
  have _h5575 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-second-factor» (X
    := (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(PerfectlyNormalSpace (sp72)) :=
  have _h5578 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic28 _ _ Shared02.fact984 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : PreconnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared02.fact996 Shared02.fact189 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h5583 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5584 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2697 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : LocallyConnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared02.fact972 Shared02.fact199 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(LocallyPathConnectedSpace (sp72)) :=
  have _h5591 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5592 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2700 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic194 _ _ _ Shared02.fact976 Shared02.fact204
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact2702 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h5601 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5602 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic68 _ _ _ fact2612 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : TopologyByExample.TotallyPathDisconnectedSpace (sp72) :=
  propLogic49 _ _ _ Shared02.fact970 Shared02.fact207 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(TotallyDisconnectedSpace (sp72)) :=
  have _h5607 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5608 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(TotallySeparatedSpace (sp72)) :=
  have _h5611 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5612 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(ZeroDimensionalSpace (sp72)) :=
  have _h5615 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5616 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  have _h5619 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5620 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(DiscreteTopology (sp72)) :=
  have _h5623 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic28 _ _ Shared02.fact988 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  have _h5626 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5627 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  have _h5630 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5631 : Nonempty (CofiniteTopology ℕ) := condition2687
  propLogic93 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic95 _ _ _ _ _ Shared02.fact979 Shared02.fact191
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : CompactSpace (sp72) :=
  propLogic49 _ _ _ Shared02.fact979 Shared02.fact172 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ParacompactSpace (sp72) :=
  propLogic101 _ _ _ Shared02.fact979 Shared02.fact200
    («conditional_rule.product-compact-paracompact» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h5640 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5641 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2604 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact2716 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h5646 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  have _h5647 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2337
  propLogic179 _ _ fact2612 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.LexicographicHilbertCube)) (Y :=
    (TopologyByExample.LexicographicHilbertCube)))
-- 100000000010000000000000000000: wedge(khalimsky-line, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness20 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6,
    fact7, fact8, fact9, fact10, fact11, fact12, fact13, fact14, fact15, fact17, fact18, fact19,
    fact20, fact21, fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29, fact30⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises20 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (1025 :
    Nat).testBit i.val) :=
  Core.mk_realises 1025 (dec_true fact0) (dec_false fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_true fact10) (dec_false fact11) (dec_false fact12) (dec_false fact13)
    (dec_false fact14) (dec_false fact15) (dec_false fact17) (dec_false fact18) (dec_false fact19)
    (dec_false fact20) (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24)
    (dec_false fact25) (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29)
    (dec_false fact30)

/-- Existence of the indicated topological profile. -/
theorem existsRow20 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1025 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises20⟩
-- 111110000010000000000000000000: wedge(knaster-kuratowski-fan, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness24 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)))) := ⟨fact31, fact32,
    fact33, fact34, fact35, fact36, fact37, fact38, fact39, fact40, fact41, fact42, fact43, fact44,
    fact45, fact46, fact48, fact49, fact50, fact47, fact51, fact52, fact53, fact54, fact55, fact56,
    fact57, fact58, fact59, fact60⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises24 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.RadialPlane)) = (fun i ↦ (1055 :
    Nat).testBit i.val) :=
  Core.mk_realises 1055 (dec_true fact31) (dec_true fact32) (dec_true fact33) (dec_true fact34)
    (dec_true fact35) (dec_false fact36) (dec_false fact37) (dec_false fact38) (dec_false fact39)
    (dec_false fact40) (dec_true fact41) (dec_false fact42) (dec_false fact43) (dec_false fact44)
    (dec_false fact45) (dec_false fact46) (dec_false fact48) (dec_false fact49) (dec_false fact50)
    (dec_false fact47) (dec_false fact51) (dec_false fact52) (dec_false fact53) (dec_false fact54)
    (dec_false fact55) (dec_false fact56) (dec_false fact57) (dec_false fact58) (dec_false fact59)
    (dec_false fact60)

/-- Existence of the indicated topological profile. -/
theorem existsRow24 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1055 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.RadialPlane)), inferInstance, realises24⟩
-- 111111000010000000000000000000: wedge(knaster-deleted-corkscrew-bouquet, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness27 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedCorkscrewBouquet)
    (TopologyByExample.RudinArcSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)))) :=
    ⟨fact72, fact73, fact74, fact75, fact76, fact78, fact79, fact82, fact84, fact86, fact89,
    fact95, fact100, fact102, fact105, fact106, fact108, fact109, fact111, fact112, fact114,
    fact116, fact117, fact119, fact120, fact123, fact125, fact126, fact128, fact129⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises27 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.RudinArcSpace)) = (fun i
    ↦ (1087 : Nat).testBit i.val) :=
  Core.mk_realises 1087 (dec_true fact72) (dec_true fact73) (dec_true fact74) (dec_true fact75)
    (dec_true fact76) (dec_true fact78) (dec_false fact79) (dec_false fact82) (dec_false fact84)
    (dec_false fact86) (dec_true fact89) (dec_false fact95) (dec_false fact100) (dec_false fact102)
    (dec_false fact105) (dec_false fact106) (dec_false fact108) (dec_false fact109) (dec_false
    fact111) (dec_false fact112) (dec_false fact114) (dec_false fact116) (dec_false fact117)
    (dec_false fact119) (dec_false fact120) (dec_false fact123) (dec_false fact125) (dec_false
    fact126) (dec_false fact128) (dec_false fact129)

/-- Existence of the indicated topological profile. -/
theorem existsRow27 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1087 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedCorkscrewBouquet)
    (TopologyByExample.RudinArcSpace)), inferInstance, realises27⟩
-- 100000010010000000000000000000: wedge(integer-broom, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness31 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact130, fact131, fact132, fact133, fact134,
    fact135, fact136, fact137, fact138, fact139, fact140, fact141, fact142, fact143, fact144,
    fact145, fact146, fact147, fact148, fact149, fact150, fact151, fact152, fact153, fact154,
    fact155, fact156, fact157, fact158, fact159⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises31 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (1153 :
    Nat).testBit i.val) :=
  Core.mk_realises 1153 (dec_true fact130) (dec_false fact131) (dec_false fact132) (dec_false
    fact133) (dec_false fact134) (dec_false fact135) (dec_false fact136) (dec_true fact137)
    (dec_false fact138) (dec_false fact139) (dec_true fact140) (dec_false fact141) (dec_false
    fact142) (dec_false fact143) (dec_false fact144) (dec_false fact145) (dec_false fact146)
    (dec_false fact147) (dec_false fact148) (dec_false fact149) (dec_false fact150) (dec_false
    fact151) (dec_false fact152) (dec_false fact153) (dec_false fact154) (dec_false fact155)
    (dec_false fact156) (dec_false fact157) (dec_false fact158) (dec_false fact159)

/-- Existence of the indicated topological profile. -/
theorem existsRow31 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1153 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises31⟩
-- 000001110010000000000000000000: indiscrete-loop-blowup(knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness32 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact160,
    fact161, fact162, fact163, fact164, fact166, fact167, fact168, fact169, fact170, fact171,
    fact172, fact173, fact174, fact175, fact176, fact177, fact178, fact179, fact180, fact181,
    fact182, fact183, fact184, fact187, fact188, fact189, fact190, fact191, fact192⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises32 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (1248 : Nat).testBit i.val) :=
  Core.mk_realises 1248 (dec_false fact160) (dec_false fact161) (dec_false fact162) (dec_false
    fact163) (dec_false fact164) (dec_true fact166) (dec_true fact167) (dec_true fact168)
    (dec_false fact169) (dec_false fact170) (dec_true fact171) (dec_false fact172) (dec_false
    fact173) (dec_false fact174) (dec_false fact175) (dec_false fact176) (dec_false fact177)
    (dec_false fact178) (dec_false fact179) (dec_false fact180) (dec_false fact181) (dec_false
    fact182) (dec_false fact183) (dec_false fact184) (dec_false fact187) (dec_false fact188)
    (dec_false fact189) (dec_false fact190) (dec_false fact191) (dec_false fact192)

/-- Existence of the indicated topological profile. -/
theorem existsRow32 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1248 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterRudinBouquet)), inferInstance,
    realises32⟩
-- 111111110010000000000000000000: wedge(unit-interval, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness33 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact193, fact194, fact195, fact196, fact197,
    fact198, fact199, fact200, fact201, fact202, fact203, fact204, fact205, fact206, fact207,
    fact208, fact209, fact210, fact211, fact212, fact213, fact214, fact215, fact216, fact217,
    fact218, fact219, fact220, fact221, fact222⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises33 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (1279 : Nat).testBit i.val) :=
  Core.mk_realises 1279 (dec_true fact193) (dec_true fact194) (dec_true fact195) (dec_true fact196)
    (dec_true fact197) (dec_true fact198) (dec_true fact199) (dec_true fact200) (dec_false fact201)
    (dec_false fact202) (dec_true fact203) (dec_false fact204) (dec_false fact205) (dec_false
    fact206) (dec_false fact207) (dec_false fact208) (dec_false fact209) (dec_false fact210)
    (dec_false fact211) (dec_false fact212) (dec_false fact213) (dec_false fact214) (dec_false
    fact215) (dec_false fact216) (dec_false fact217) (dec_false fact218) (dec_false fact219)
    (dec_false fact220) (dec_false fact221) (dec_false fact222)

/-- Existence of the indicated topological profile. -/
theorem existsRow33 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1279 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterRudinBouquet)),
    inferInstance, realises33⟩
-- 100000000010000011000000000000: wedge( wedge( knaster-non-urysohn-bouquet,
--   knaster-rudin-bouquet), open-extension( rationals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness210 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))))) := ⟨fact230, fact231, fact232, fact233, fact234,
    fact235, fact236, fact243, fact246, fact247, fact252, fact256, fact257, fact258, fact259,
    fact260, fact264, fact263, fact266, fact267, fact268, fact269, fact270, fact271, fact272,
    fact273, fact274, fact276, fact283, fact286⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises210 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)) (TopologyByExample.OpenExtension (ℚ))) = (fun i ↦
    (197633 : Nat).testBit i.val) :=
  Core.mk_realises 197633 (dec_true fact230) (dec_false fact231) (dec_false fact232) (dec_false
    fact233) (dec_false fact234) (dec_false fact235) (dec_false fact236) (dec_false fact243)
    (dec_false fact246) (dec_false fact247) (dec_true fact252) (dec_false fact256) (dec_false
    fact257) (dec_false fact258) (dec_false fact259) (dec_false fact260) (dec_true fact264)
    (dec_true fact263) (dec_false fact266) (dec_false fact267) (dec_false fact268) (dec_false
    fact269) (dec_false fact270) (dec_false fact271) (dec_false fact272) (dec_false fact273)
    (dec_false fact274) (dec_false fact276) (dec_false fact283) (dec_false fact286)

/-- Existence of the indicated topological profile. -/
theorem existsRow210 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (197633
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))
    (TopologyByExample.OpenExtension (ℚ))), inferInstance, realises210⟩
-- 100000010010000011000000000000: wedge(sierpinski-space, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness211 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact287, fact288, fact289, fact290, fact291,
    fact292, fact293, fact294, fact295, fact296, fact297, fact298, fact299, fact300, fact301,
    fact302, fact304, fact303, fact305, fact306, fact307, fact308, fact309, fact310, fact311,
    fact312, fact313, fact314, fact315, fact316⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises211 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (197761 : Nat).testBit i.val) :=
  Core.mk_realises 197761 (dec_true fact287) (dec_false fact288) (dec_false fact289) (dec_false
    fact290) (dec_false fact291) (dec_false fact292) (dec_false fact293) (dec_true fact294)
    (dec_false fact295) (dec_false fact296) (dec_true fact297) (dec_false fact298) (dec_false
    fact299) (dec_false fact300) (dec_false fact301) (dec_false fact302) (dec_true fact304)
    (dec_true fact303) (dec_false fact305) (dec_false fact306) (dec_false fact307) (dec_false
    fact308) (dec_false fact309) (dec_false fact310) (dec_false fact311) (dec_false fact312)
    (dec_false fact313) (dec_false fact314) (dec_false fact315) (dec_false fact316)

/-- Existence of the indicated topological profile. -/
theorem existsRow211 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (197761
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterRudinBouquet)),
    inferInstance, realises211⟩
-- 111111110000000000010000000000: sum(knaster-rudin-bouquet, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness304 : (T0Space ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T1Space ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T25Space ((TopologyByExample.KnasterRudinBouquet)
    ⊕ (TopologyByExample.KnasterRudinBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet))) ∧
    (RegularSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet))) ∧
    (NormalSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact317, fact318, fact319, fact320, fact321,
    fact322, fact323, fact324, fact325, fact326, fact328, fact329, fact330, fact331, fact332,
    fact333, fact334, fact335, fact336, fact337, fact338, fact339, fact340, fact341, fact342,
    fact343, fact344, fact345, fact346, fact347⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises304 : Core.studyRow ((TopologyByExample.KnasterRudinBouquet) ⊕
    (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦ (524543 : Nat).testBit i.val) :=
  Core.mk_realises 524543 (dec_true fact317) (dec_true fact318) (dec_true fact319) (dec_true
    fact320) (dec_true fact321) (dec_true fact322) (dec_true fact323) (dec_true fact324) (dec_false
    fact325) (dec_false fact326) (dec_false fact328) (dec_false fact329) (dec_false fact330)
    (dec_false fact331) (dec_false fact332) (dec_false fact333) (dec_false fact334) (dec_false
    fact335) (dec_false fact336) (dec_true fact337) (dec_false fact338) (dec_false fact339)
    (dec_false fact340) (dec_false fact341) (dec_false fact342) (dec_false fact343) (dec_false
    fact344) (dec_false fact345) (dec_false fact346) (dec_false fact347)

/-- Existence of the indicated topological profile. -/
theorem existsRow304 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524543
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterRudinBouquet) ⊕ (TopologyByExample.KnasterRudinBouquet)),
    inferInstance, realises304⟩
-- 111111110010000000010000000000: wedge(bernstein-connected-set, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness313 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact348, fact349, fact350, fact351, fact352,
    fact353, fact354, fact355, fact356, fact357, fact358, fact359, fact360, fact361, fact362,
    fact363, fact364, fact365, fact366, fact367, fact368, fact369, fact370, fact371, fact372,
    fact373, fact374, fact375, fact376, fact377⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises313 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦
    (525567 : Nat).testBit i.val) :=
  Core.mk_realises 525567 (dec_true fact348) (dec_true fact349) (dec_true fact350) (dec_true
    fact351) (dec_true fact352) (dec_true fact353) (dec_true fact354) (dec_true fact355) (dec_false
    fact356) (dec_false fact357) (dec_true fact358) (dec_false fact359) (dec_false fact360)
    (dec_false fact361) (dec_false fact362) (dec_false fact363) (dec_false fact364) (dec_false
    fact365) (dec_false fact366) (dec_true fact367) (dec_false fact368) (dec_false fact369)
    (dec_false fact370) (dec_false fact371) (dec_false fact372) (dec_false fact373) (dec_false
    fact374) (dec_false fact375) (dec_false fact376) (dec_false fact377)

/-- Existence of the indicated topological profile. -/
theorem existsRow313 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525567
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises313⟩
-- 110000000010000011010000000000: wedge(dispersion-cantor-chain, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness342 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)))) := ⟨fact378, fact379, fact380, fact381, fact382,
    fact383, fact384, fact385, fact386, fact387, fact388, fact389, fact390, fact391, fact392,
    fact393, fact395, fact394, fact396, fact397, fact398, fact399, fact400, fact401, fact402,
    fact403, fact404, fact405, fact406, fact407⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises342 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.KnasterRudinBouquet)) = (fun i ↦
    (721923 : Nat).testBit i.val) :=
  Core.mk_realises 721923 (dec_true fact378) (dec_true fact379) (dec_false fact380) (dec_false
    fact381) (dec_false fact382) (dec_false fact383) (dec_false fact384) (dec_false fact385)
    (dec_false fact386) (dec_false fact387) (dec_true fact388) (dec_false fact389) (dec_false
    fact390) (dec_false fact391) (dec_false fact392) (dec_false fact393) (dec_true fact395)
    (dec_true fact394) (dec_false fact396) (dec_true fact397) (dec_false fact398) (dec_false
    fact399) (dec_false fact400) (dec_false fact401) (dec_false fact402) (dec_false fact403)
    (dec_false fact404) (dec_false fact405) (dec_false fact406) (dec_false fact407)

/-- Existence of the indicated topological profile. -/
theorem existsRow342 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721923
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises342⟩
-- 111000000010000011010000000000: wedge(knaster-non-urysohn-bouquet, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness343 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)))) :=
    ⟨fact229, fact261, fact408, fact409, fact410, fact412, fact413, fact242, fact245, fact415,
    fact251, fact255, fact417, fact418, fact420, fact422, fact423, fact262, fact265, fact425,
    fact426, fact428, fact430, fact432, fact433, fact436, fact438, fact275, fact282, fact285⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises343 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterNonUrysohnBouquet) (TopologyByExample.KnasterRudinBouquet)) = (fun i
    ↦ (721927 : Nat).testBit i.val) :=
  Core.mk_realises 721927 (dec_true fact229) (dec_true fact261) (dec_true fact408) (dec_false
    fact409) (dec_false fact410) (dec_false fact412) (dec_false fact413) (dec_false fact242)
    (dec_false fact245) (dec_false fact415) (dec_true fact251) (dec_false fact255) (dec_false
    fact417) (dec_false fact418) (dec_false fact420) (dec_false fact422) (dec_true fact423)
    (dec_true fact262) (dec_false fact265) (dec_true fact425) (dec_false fact426) (dec_false
    fact428) (dec_false fact430) (dec_false fact432) (dec_false fact433) (dec_false fact436)
    (dec_false fact438) (dec_false fact275) (dec_false fact282) (dec_false fact285)

/-- Existence of the indicated topological profile. -/
theorem existsRow343 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721927
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterNonUrysohnBouquet)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises343⟩
-- 111111000010000011010000000000: wedge(knaster-deleted-corkscrew-bouquet, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness347 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedCorkscrewBouquet)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet))))
    := ⟨fact439, fact440, fact441, fact442, fact443, fact444, fact445, fact446, fact447, fact448,
    fact449, fact450, fact451, fact452, fact453, fact454, fact456, fact455, fact457, fact459,
    fact460, fact461, fact462, fact463, fact464, fact465, fact466, fact467, fact468, fact469⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises347 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedCorkscrewBouquet) (TopologyByExample.KnasterRudinBouquet)) =
    (fun i ↦ (721983 : Nat).testBit i.val) :=
  Core.mk_realises 721983 (dec_true fact439) (dec_true fact440) (dec_true fact441) (dec_true
    fact442) (dec_true fact443) (dec_true fact444) (dec_false fact445) (dec_false fact446)
    (dec_false fact447) (dec_false fact448) (dec_true fact449) (dec_false fact450) (dec_false
    fact451) (dec_false fact452) (dec_false fact453) (dec_false fact454) (dec_true fact456)
    (dec_true fact455) (dec_false fact457) (dec_true fact459) (dec_false fact460) (dec_false
    fact461) (dec_false fact462) (dec_false fact463) (dec_false fact464) (dec_false fact465)
    (dec_false fact466) (dec_false fact467) (dec_false fact468) (dec_false fact469)

/-- Existence of the indicated topological profile. -/
theorem existsRow347 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721983
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedCorkscrewBouquet)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises347⟩
-- 111111100010000011010000000000: wedge(knaster-deleted-plank-bouquet, knaster-rudin-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness348 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedPlankBouquet)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedPlankBouquet)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedPlankBouquet)
    (TopologyByExample.KnasterRudinBouquet))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)))) :=
    ⟨fact475, fact476, fact477, fact481, fact483, fact484, fact485, fact487, fact489, fact491,
    fact495, fact500, fact505, fact509, fact510, fact512, fact514, fact513, fact515, fact516,
    fact518, fact520, fact522, fact524, fact525, fact528, fact530, fact531, fact532, fact533⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises348 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterDeletedPlankBouquet) (TopologyByExample.KnasterRudinBouquet)) = (fun
    i ↦ (722047 : Nat).testBit i.val) :=
  Core.mk_realises 722047 (dec_true fact475) (dec_true fact476) (dec_true fact477) (dec_true
    fact481) (dec_true fact483) (dec_true fact484) (dec_true fact485) (dec_false fact487)
    (dec_false fact489) (dec_false fact491) (dec_true fact495) (dec_false fact500) (dec_false
    fact505) (dec_false fact509) (dec_false fact510) (dec_false fact512) (dec_true fact514)
    (dec_true fact513) (dec_false fact515) (dec_true fact516) (dec_false fact518) (dec_false
    fact520) (dec_false fact522) (dec_false fact524) (dec_false fact525) (dec_false fact528)
    (dec_false fact530) (dec_false fact531) (dec_false fact532) (dec_false fact533)

/-- Existence of the indicated topological profile. -/
theorem existsRow348 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (722047
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterDeletedPlankBouquet)
    (TopologyByExample.KnasterRudinBouquet)), inferInstance, realises348⟩
-- 111111110010000011010000000000: knaster-rudin-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness349 : (T0Space TopologyByExample.KnasterRudinBouquet) ∧ (T1Space
    TopologyByExample.KnasterRudinBouquet) ∧ (T2Space TopologyByExample.KnasterRudinBouquet) ∧
    (T25Space TopologyByExample.KnasterRudinBouquet) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KnasterRudinBouquet) ∧
    (RegularSpace TopologyByExample.KnasterRudinBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterRudinBouquet) ∧ (NormalSpace TopologyByExample.KnasterRudinBouquet) ∧
    (¬(CompletelyNormalSpace TopologyByExample.KnasterRudinBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterRudinBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterRudinBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterRudinBouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterRudinBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(CompactSpace
    TopologyByExample.KnasterRudinBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterRudinBouquet)) := ⟨Shared01.fact520, Shared01.fact515,
    Shared01.fact506, Shared01.fact536, Shared01.fact521, fact165, Shared01.fact517,
    Shared01.fact514, Shared01.fact501, Shared01.fact511, Shared01.fact518, Shared01.fact531,
    Shared01.fact505, Shared01.fact526, Shared01.fact528, Shared01.fact525, Shared01.fact500,
    Shared01.fact499, Shared01.fact534, Shared01.fact527, Shared01.fact532, Shared01.fact535,
    Shared01.fact537, Shared01.fact533, Shared01.fact503, Shared01.fact512, Shared01.fact513,
    Shared01.fact507, Shared01.fact510, Shared01.fact529⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises349 : Core.studyRow (TopologyByExample.KnasterRudinBouquet) = (fun i ↦ (722175 :
    Nat).testBit i.val) :=
  Core.mk_realises 722175 (dec_true Shared01.fact520) (dec_true Shared01.fact515) (dec_true
    Shared01.fact506) (dec_true Shared01.fact536) (dec_true Shared01.fact521) (dec_true fact165)
    (dec_true Shared01.fact517) (dec_true Shared01.fact514) (dec_false Shared01.fact501) (dec_false
    Shared01.fact511) (dec_true Shared01.fact518) (dec_false Shared01.fact531) (dec_false
    Shared01.fact505) (dec_false Shared01.fact526) (dec_false Shared01.fact528) (dec_false
    Shared01.fact525) (dec_true Shared01.fact500) (dec_true Shared01.fact499) (dec_false
    Shared01.fact534) (dec_true Shared01.fact527) (dec_false Shared01.fact532) (dec_false
    Shared01.fact535) (dec_false Shared01.fact537) (dec_false Shared01.fact533) (dec_false
    Shared01.fact503) (dec_false Shared01.fact512) (dec_false Shared01.fact513) (dec_false
    Shared01.fact507) (dec_false Shared01.fact510) (dec_false Shared01.fact529)

/-- Existence of the indicated topological profile. -/
theorem existsRow349 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (722175
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterRudinBouquet), inferInstance, realises349⟩
-- 111110000010000000000000000100: wedge(half-disc, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness451 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.KnasterKuratowskiFan))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)))) := ⟨fact534, fact535, fact536, fact537, fact538,
    fact539, fact540, fact541, fact542, fact543, fact544, fact545, fact546, fact547, fact548,
    fact549, fact551, fact552, fact553, fact550, fact554, fact555, fact556, fact557, fact558,
    fact559, fact560, fact561, fact562, fact563⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises451 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (134218783 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218783 (dec_true fact534) (dec_true fact535) (dec_true fact536) (dec_true
    fact537) (dec_true fact538) (dec_false fact539) (dec_false fact540) (dec_false fact541)
    (dec_false fact542) (dec_false fact543) (dec_true fact544) (dec_false fact545) (dec_false
    fact546) (dec_false fact547) (dec_false fact548) (dec_false fact549) (dec_false fact551)
    (dec_false fact552) (dec_false fact553) (dec_false fact550) (dec_false fact554) (dec_false
    fact555) (dec_false fact556) (dec_false fact557) (dec_false fact558) (dec_false fact559)
    (dec_false fact560) (dec_true fact561) (dec_false fact562) (dec_false fact563)

/-- Existence of the indicated topological profile. -/
theorem existsRow451 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218783 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.KnasterKuratowskiFan)), inferInstance, realises451⟩
-- 000001100010000000000000000100: indiscrete-loop-blowup(knaster-deleted-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness455 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) := ⟨fact564, fact565, fact566, fact567,
    fact568, fact569, fact570, fact571, fact572, fact573, fact574, fact575, fact576, fact577,
    fact578, fact579, fact580, fact581, fact582, fact583, fact584, fact585, fact586, fact587,
    fact590, fact591, fact592, fact594, fact595, fact596⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises455 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)) = (fun i ↦ (134218848 : Nat).testBit i.val) :=
  Core.mk_realises 134218848 (dec_false fact564) (dec_false fact565) (dec_false fact566) (dec_false
    fact567) (dec_false fact568) (dec_true fact569) (dec_true fact570) (dec_false fact571)
    (dec_false fact572) (dec_false fact573) (dec_true fact574) (dec_false fact575) (dec_false
    fact576) (dec_false fact577) (dec_false fact578) (dec_false fact579) (dec_false fact580)
    (dec_false fact581) (dec_false fact582) (dec_false fact583) (dec_false fact584) (dec_false
    fact585) (dec_false fact586) (dec_false fact587) (dec_false fact590) (dec_false fact591)
    (dec_false fact592) (dec_true fact594) (dec_false fact595) (dec_false fact596)

/-- Existence of the indicated topological profile. -/
theorem existsRow455 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218848 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)),
    inferInstance, realises455⟩
-- 000001110010000000000000000100: indiscrete-loop-blowup(knaster-omega-one-tychonoff-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness459 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))
    ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) := ⟨fact601, fact602, fact603, fact604,
    fact605, fact610, fact611, fact612, fact614, fact616, fact620, fact623, fact625, fact627,
    fact629, fact630, fact631, fact632, fact633, fact634, fact635, fact636, fact637, fact638,
    fact643, fact644, fact645, fact647, fact650, fact651⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises459 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) = (fun i ↦ (134218976 : Nat).testBit
    i.val) :=
  Core.mk_realises 134218976 (dec_false fact601) (dec_false fact602) (dec_false fact603) (dec_false
    fact604) (dec_false fact605) (dec_true fact610) (dec_true fact611) (dec_true fact612)
    (dec_false fact614) (dec_false fact616) (dec_true fact620) (dec_false fact623) (dec_false
    fact625) (dec_false fact627) (dec_false fact629) (dec_false fact630) (dec_false fact631)
    (dec_false fact632) (dec_false fact633) (dec_false fact634) (dec_false fact635) (dec_false
    fact636) (dec_false fact637) (dec_false fact638) (dec_false fact643) (dec_false fact644)
    (dec_false fact645) (dec_true fact647) (dec_false fact650) (dec_false fact651)

/-- Existence of the indicated topological profile. -/
theorem existsRow459 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218976 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOneTychonoffBouquet)),
    inferInstance, realises459⟩
-- 000001111010000000000000000100: wedge(knaster-kuratowski-fan, indiscrete-loop-blowup(long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness463 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) := ⟨fact653, fact654, fact655, fact656, fact657, fact658,
    fact659, fact660, fact661, fact662, fact663, fact664, fact665, fact666, fact667, fact668,
    fact675, fact677, fact678, fact679, fact680, fact681, fact682, fact683, fact684, fact685,
    fact686, fact687, fact688, fact689⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises463 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))) = (fun i ↦ (134219232 : Nat).testBit i.val) :=
  Core.mk_realises 134219232 (dec_false fact653) (dec_false fact654) (dec_false fact655) (dec_false
    fact656) (dec_false fact657) (dec_true fact658) (dec_true fact659) (dec_true fact660) (dec_true
    fact661) (dec_false fact662) (dec_true fact663) (dec_false fact664) (dec_false fact665)
    (dec_false fact666) (dec_false fact667) (dec_false fact668) (dec_false fact675) (dec_false
    fact677) (dec_false fact678) (dec_false fact679) (dec_false fact680) (dec_false fact681)
    (dec_false fact682) (dec_false fact683) (dec_false fact684) (dec_false fact685) (dec_false
    fact686) (dec_true fact687) (dec_false fact688) (dec_false fact689)

/-- Existence of the indicated topological profile. -/
theorem existsRow463 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219232 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))), inferInstance,
    realises463⟩
-- 111111111010000000000000000100: wedge(knaster-kuratowski-fan, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness464 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)))) := ⟨fact690, fact691, fact692, fact693, fact694, fact695,
    fact696, fact697, fact698, fact699, fact700, fact701, fact702, fact703, fact704, fact705,
    fact707, fact708, fact709, fact706, fact710, fact711, fact712, fact713, fact714, fact715,
    fact716, fact717, fact718, fact719⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises464 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.LongLine)) = (fun i ↦ (134219263 :
    Nat).testBit i.val) :=
  Core.mk_realises 134219263 (dec_true fact690) (dec_true fact691) (dec_true fact692) (dec_true
    fact693) (dec_true fact694) (dec_true fact695) (dec_true fact696) (dec_true fact697) (dec_true
    fact698) (dec_false fact699) (dec_true fact700) (dec_false fact701) (dec_false fact702)
    (dec_false fact703) (dec_false fact704) (dec_false fact705) (dec_false fact707) (dec_false
    fact708) (dec_false fact709) (dec_false fact706) (dec_false fact710) (dec_false fact711)
    (dec_false fact712) (dec_false fact713) (dec_false fact714) (dec_false fact715) (dec_false
    fact716) (dec_true fact717) (dec_false fact718) (dec_false fact719)

/-- Existence of the indicated topological profile. -/
theorem existsRow464 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219263 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.LongLine)), inferInstance, realises464⟩
-- 111111111110000000000000000100: wedge(unit-interval, knaster-bing-h-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness466 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧
    (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet))))
    := ⟨fact720, fact721, fact722, fact723, fact724, fact725, fact726, fact727, fact728, fact729,
    fact730, fact731, fact732, fact733, fact734, fact735, fact737, fact738, fact739, fact740,
    fact741, fact742, fact743, fact744, fact745, fact746, fact747, fact748, fact749, fact750⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises466 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterBingHBouquet)) = (fun i ↦ (134219775 : Nat).testBit i.val) :=
  Core.mk_realises 134219775 (dec_true fact720) (dec_true fact721) (dec_true fact722) (dec_true
    fact723) (dec_true fact724) (dec_true fact725) (dec_true fact726) (dec_true fact727) (dec_true
    fact728) (dec_true fact729) (dec_true fact730) (dec_false fact731) (dec_false fact732)
    (dec_false fact733) (dec_false fact734) (dec_false fact735) (dec_false fact737) (dec_false
    fact738) (dec_false fact739) (dec_false fact740) (dec_false fact741) (dec_false fact742)
    (dec_false fact743) (dec_false fact744) (dec_false fact745) (dec_false fact746) (dec_false
    fact747) (dec_true fact748) (dec_false fact749) (dec_false fact750)

/-- Existence of the indicated topological profile. -/
theorem existsRow466 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219775 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterBingHBouquet)),
    inferInstance, realises466⟩
-- 000001110011000000000000000100: indiscrete-tail-blowup( uniform-cone(
--   knaster-omega-one-tychonoff-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness474 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) := ⟨fact752, fact753, fact757, fact758,
    fact759, fact761, fact763, fact766, fact768, fact770, fact772, fact755, fact756, fact774,
    fact776, fact777, fact778, fact779, fact780, fact781, fact782, fact783, fact784, fact785,
    fact788, fact789, fact790, fact792, fact794, fact796⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises474 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) = (fun i ↦
    (134221024 : Nat).testBit i.val) :=
  Core.mk_realises 134221024 (dec_false fact752) (dec_false fact753) (dec_false fact757) (dec_false
    fact758) (dec_false fact759) (dec_true fact761) (dec_true fact763) (dec_true fact766)
    (dec_false fact768) (dec_false fact770) (dec_true fact772) (dec_true fact755) (dec_false
    fact756) (dec_false fact774) (dec_false fact776) (dec_false fact777) (dec_false fact778)
    (dec_false fact779) (dec_false fact780) (dec_false fact781) (dec_false fact782) (dec_false
    fact783) (dec_false fact784) (dec_false fact785) (dec_false fact788) (dec_false fact789)
    (dec_false fact790) (dec_true fact792) (dec_false fact794) (dec_false fact796)

/-- Existence of the indicated topological profile. -/
theorem existsRow474 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134221024 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))), inferInstance, realises474⟩
-- 111000000011100000000000000100: uniform-cone(knaster-non-urysohn-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness482 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)))) := ⟨fact797, fact798, fact799, fact800,
    fact801, fact802, fact803, fact804, fact805, fact806, fact808, fact807, fact809, fact810,
    fact811, fact812, fact813, fact814, fact815, fact817, fact820, fact821, fact822, fact823,
    fact819, fact818, fact824, fact826, fact827, fact828⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises482 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KnasterNonUrysohnBouquet)) = (fun i ↦ (134224903 : Nat).testBit i.val) :=
  Core.mk_realises 134224903 (dec_true fact797) (dec_true fact798) (dec_true fact799) (dec_false
    fact800) (dec_false fact801) (dec_false fact802) (dec_false fact803) (dec_false fact804)
    (dec_false fact805) (dec_false fact806) (dec_true fact808) (dec_true fact807) (dec_true
    fact809) (dec_false fact810) (dec_false fact811) (dec_false fact812) (dec_false fact813)
    (dec_false fact814) (dec_false fact815) (dec_false fact817) (dec_false fact820) (dec_false
    fact821) (dec_false fact822) (dec_false fact823) (dec_false fact819) (dec_false fact818)
    (dec_false fact824) (dec_true fact826) (dec_false fact827) (dec_false fact828)

/-- Existence of the indicated topological profile. -/
theorem existsRow482 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224903 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KnasterNonUrysohnBouquet)), inferInstance,
    realises482⟩
-- 000001100011100000000000000100: uniform-cone( indiscrete-loop-blowup(
--   knaster-deleted-plank-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness488 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(T1Space (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(T25Space (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (RegularSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))))) := ⟨fact829, fact830, fact831, fact832,
    fact833, fact834, fact835, fact836, fact837, fact838, fact840, fact839, fact841, fact842,
    fact843, fact844, fact846, fact847, fact848, fact849, fact850, fact851, fact852, fact853,
    fact855, fact854, fact856, fact857, fact858, fact859⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises488 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterDeletedPlankBouquet))) = (fun
    i ↦ (134224992 : Nat).testBit i.val) :=
  Core.mk_realises 134224992 (dec_false fact829) (dec_false fact830) (dec_false fact831) (dec_false
    fact832) (dec_false fact833) (dec_true fact834) (dec_true fact835) (dec_false fact836)
    (dec_false fact837) (dec_false fact838) (dec_true fact840) (dec_true fact839) (dec_true
    fact841) (dec_false fact842) (dec_false fact843) (dec_false fact844) (dec_false fact846)
    (dec_false fact847) (dec_false fact848) (dec_false fact849) (dec_false fact850) (dec_false
    fact851) (dec_false fact852) (dec_false fact853) (dec_false fact855) (dec_false fact854)
    (dec_false fact856) (dec_true fact857) (dec_false fact858) (dec_false fact859)

/-- Existence of the indicated topological profile. -/
theorem existsRow488 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224992 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterDeletedPlankBouquet))), inferInstance, realises488⟩
-- 000001110011100000000000000100: indiscrete-loop-blowup( uniform-cone(
--   knaster-omega-one-tychonoff-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness492 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))))) := ⟨fact860, fact861, fact862, fact863,
    fact864, fact865, fact866, fact867, fact868, fact869, fact870, fact871, fact873, fact874,
    fact875, fact876, fact877, fact878, fact879, fact880, fact881, fact882, fact883, fact884,
    fact886, fact887, fact888, fact889, fact890, fact891⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises492 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) = (fun i ↦
    (134225120 : Nat).testBit i.val) :=
  Core.mk_realises 134225120 (dec_false fact860) (dec_false fact861) (dec_false fact862) (dec_false
    fact863) (dec_false fact864) (dec_true fact865) (dec_true fact866) (dec_true fact867)
    (dec_false fact868) (dec_false fact869) (dec_true fact870) (dec_true fact871) (dec_true
    fact873) (dec_false fact874) (dec_false fact875) (dec_false fact876) (dec_false fact877)
    (dec_false fact878) (dec_false fact879) (dec_false fact880) (dec_false fact881) (dec_false
    fact882) (dec_false fact883) (dec_false fact884) (dec_false fact886) (dec_false fact887)
    (dec_false fact888) (dec_true fact889) (dec_false fact890) (dec_false fact891)

/-- Existence of the indicated topological profile. -/
theorem existsRow492 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225120 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))), inferInstance, realises492⟩
-- 111111110011100000000000000100: uniform-cone(knaster-omega-one-tychonoff-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness493 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T25Space
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) := ⟨fact893, fact894, fact895, fact898,
    fact899, fact760, fact762, fact765, fact767, fact769, fact771, fact754, fact872, fact773,
    fact775, fact900, fact901, fact902, fact903, fact905, fact909, fact910, fact911, fact912,
    fact908, fact907, fact914, fact791, fact793, fact795⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises493 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) = (fun i ↦ (134225151 : Nat).testBit
    i.val) :=
  Core.mk_realises 134225151 (dec_true fact893) (dec_true fact894) (dec_true fact895) (dec_true
    fact898) (dec_true fact899) (dec_true fact760) (dec_true fact762) (dec_true fact765) (dec_false
    fact767) (dec_false fact769) (dec_true fact771) (dec_true fact754) (dec_true fact872)
    (dec_false fact773) (dec_false fact775) (dec_false fact900) (dec_false fact901) (dec_false
    fact902) (dec_false fact903) (dec_false fact905) (dec_false fact909) (dec_false fact910)
    (dec_false fact911) (dec_false fact912) (dec_false fact908) (dec_false fact907) (dec_false
    fact914) (dec_true fact791) (dec_false fact793) (dec_false fact795)

/-- Existence of the indicated topological profile. -/
theorem existsRow493 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225151 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KnasterOmegaOneTychonoffBouquet)),
    inferInstance, realises493⟩
-- 000000000011011100000000000100: wedge( open-extension( countable-power( interlocking-interval)),
--   line-countably-many-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness632 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)))) :=
    ⟨fact918, fact919, fact923, fact925, fact927, fact930, fact932, fact936, fact938, fact940,
    fact942, fact943, fact944, fact948, fact949, fact950, fact951, fact955, fact954, fact958,
    fact960, fact962, fact965, fact967, fact970, fact972, fact974, fact977, fact980, fact982⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises632 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.LineWithOrigins ℕ)) = (fun i ↦ (134278144 : Nat).testBit i.val) :=
  Core.mk_realises 134278144 (dec_false fact918) (dec_false fact919) (dec_false fact923) (dec_false
    fact925) (dec_false fact927) (dec_false fact930) (dec_false fact932) (dec_false fact936)
    (dec_false fact938) (dec_false fact940) (dec_true fact942) (dec_true fact943) (dec_false
    fact944) (dec_true fact948) (dec_true fact949) (dec_true fact950) (dec_false fact951)
    (dec_false fact955) (dec_false fact954) (dec_false fact958) (dec_false fact960) (dec_false
    fact962) (dec_false fact965) (dec_false fact967) (dec_false fact970) (dec_false fact972)
    (dec_false fact974) (dec_true fact977) (dec_false fact980) (dec_false fact982)

/-- Existence of the indicated topological profile. -/
theorem existsRow632 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134278144 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.LineWithOrigins ℕ)),
    inferInstance, realises632⟩
-- 100000000011011100000000000100: wedge(overlapping-interval, line-countably-many-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness633 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)))) := ⟨fact984, fact985, fact986, fact987, fact988,
    fact989, fact990, fact991, fact992, fact993, fact994, fact995, fact996, fact997, fact998,
    fact999, fact1001, fact1002, fact1000, fact1003, fact1004, fact1005, fact1006, fact1007,
    fact1008, fact1009, fact1010, fact1011, fact1012, fact1013⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises633 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins ℕ)) = (fun i ↦
    (134278145 : Nat).testBit i.val) :=
  Core.mk_realises 134278145 (dec_true fact984) (dec_false fact985) (dec_false fact986) (dec_false
    fact987) (dec_false fact988) (dec_false fact989) (dec_false fact990) (dec_false fact991)
    (dec_false fact992) (dec_false fact993) (dec_true fact994) (dec_true fact995) (dec_false
    fact996) (dec_true fact997) (dec_true fact998) (dec_true fact999) (dec_false fact1001)
    (dec_false fact1002) (dec_false fact1000) (dec_false fact1003) (dec_false fact1004) (dec_false
    fact1005) (dec_false fact1006) (dec_false fact1007) (dec_false fact1008) (dec_false fact1009)
    (dec_false fact1010) (dec_true fact1011) (dec_false fact1012) (dec_false fact1013)

/-- Existence of the indicated topological profile. -/
theorem existsRow633 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134278145 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins ℕ)), inferInstance, realises633⟩
-- 110000000011011100000000000100: line-countably-many-origins

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness634 : (T0Space (TopologyByExample.LineWithOrigins ℕ)) ∧ (T1Space
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (¬(T2Space (TopologyByExample.LineWithOrigins ℕ))) ∧
    (¬(T25Space (TopologyByExample.LineWithOrigins ℕ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.LineWithOrigins ℕ))) ∧
    (¬(RegularSpace (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(NormalSpace (TopologyByExample.LineWithOrigins
    ℕ))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.LineWithOrigins ℕ))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.LineWithOrigins ℕ))) ∧ (PreconnectedSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (LocallyConnectedSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(DiscreteTopology
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.LineWithOrigins ℕ))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.LineWithOrigins ℕ)) ∧ (¬(CompactSpace (TopologyByExample.LineWithOrigins
    ℕ))) ∧ (¬(ParacompactSpace (TopologyByExample.LineWithOrigins ℕ))) := ⟨fact983, fact915,
    fact922, fact924, fact926, fact929, fact931, fact935, fact937, fact939, fact941, fact920,
    fact921, fact947, fact946, fact945, fact1014, fact1015, fact953, fact957, fact959, fact961,
    fact964, fact966, fact969, fact971, fact973, fact933, fact979, fact981⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises634 : Core.studyRow (TopologyByExample.LineWithOrigins ℕ) = (fun i ↦ (134278147 :
    Nat).testBit i.val) :=
  Core.mk_realises 134278147 (dec_true fact983) (dec_true fact915) (dec_false fact922) (dec_false
    fact924) (dec_false fact926) (dec_false fact929) (dec_false fact931) (dec_false fact935)
    (dec_false fact937) (dec_false fact939) (dec_true fact941) (dec_true fact920) (dec_false
    fact921) (dec_true fact947) (dec_true fact946) (dec_true fact945) (dec_false fact1014)
    (dec_false fact1015) (dec_false fact953) (dec_false fact957) (dec_false fact959) (dec_false
    fact961) (dec_false fact964) (dec_false fact966) (dec_false fact969) (dec_false fact971)
    (dec_false fact973) (dec_true fact933) (dec_false fact979) (dec_false fact981)

/-- Existence of the indicated topological profile. -/
theorem existsRow634 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134278147 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LineWithOrigins ℕ), inferInstance, realises634⟩
-- 100000000010000011000000000100: wedge(sierpinski-space, knaster-non-urysohn-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness656 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)))) :=
    ⟨fact1016, fact1017, fact1018, fact1019, fact1020, fact1021, fact1022, fact1023, fact1024,
    fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031, fact1033, fact1032,
    fact1034, fact1035, fact1036, fact1037, fact1038, fact1039, fact1040, fact1041, fact1042,
    fact1043, fact1044, fact1045⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises656 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterNonUrysohnBouquet)) = (fun i ↦ (134415361 : Nat).testBit i.val) :=
  Core.mk_realises 134415361 (dec_true fact1016) (dec_false fact1017) (dec_false fact1018)
    (dec_false fact1019) (dec_false fact1020) (dec_false fact1021) (dec_false fact1022) (dec_false
    fact1023) (dec_false fact1024) (dec_false fact1025) (dec_true fact1026) (dec_false fact1027)
    (dec_false fact1028) (dec_false fact1029) (dec_false fact1030) (dec_false fact1031) (dec_true
    fact1033) (dec_true fact1032) (dec_false fact1034) (dec_false fact1035) (dec_false fact1036)
    (dec_false fact1037) (dec_false fact1038) (dec_false fact1039) (dec_false fact1040) (dec_false
    fact1041) (dec_false fact1042) (dec_true fact1043) (dec_false fact1044) (dec_false fact1045)

/-- Existence of the indicated topological profile. -/
theorem existsRow656 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134415361 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterNonUrysohnBouquet)),
    inferInstance, realises656⟩
-- 100000010010000011000000000100: wedge(sierpinski-space, knaster-omega-one-tychonoff-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness657 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) := ⟨fact1046, fact1047, fact1048,
    fact1049, fact1050, fact1051, fact1052, fact1053, fact1054, fact1055, fact1056, fact1057,
    fact1058, fact1059, fact1060, fact1062, fact1064, fact1063, fact1065, fact1066, fact1068,
    fact1070, fact1073, fact1075, fact1076, fact1077, fact1078, fact1079, fact1080, fact1081⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises657 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) = (fun i ↦ (134415489 : Nat).testBit
    i.val) :=
  Core.mk_realises 134415489 (dec_true fact1046) (dec_false fact1047) (dec_false fact1048)
    (dec_false fact1049) (dec_false fact1050) (dec_false fact1051) (dec_false fact1052) (dec_true
    fact1053) (dec_false fact1054) (dec_false fact1055) (dec_true fact1056) (dec_false fact1057)
    (dec_false fact1058) (dec_false fact1059) (dec_false fact1060) (dec_false fact1062) (dec_true
    fact1064) (dec_true fact1063) (dec_false fact1065) (dec_false fact1066) (dec_false fact1068)
    (dec_false fact1070) (dec_false fact1073) (dec_false fact1075) (dec_false fact1076) (dec_false
    fact1077) (dec_false fact1078) (dec_true fact1079) (dec_false fact1080) (dec_false fact1081)

/-- Existence of the indicated topological profile. -/
theorem existsRow657 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134415489 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterOmegaOneTychonoffBouquet)),
    inferInstance, realises657⟩
-- 100000011010000011000000000100: wedge(sierpinski-space, knaster-bing-h-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness658 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)))) :=
    ⟨fact1082, fact1083, fact1084, fact1085, fact1086, fact1087, fact1088, fact1089, fact1090,
    fact1091, fact1092, fact1093, fact1094, fact1095, fact1096, fact1097, fact1099, fact1098,
    fact1100, fact1101, fact1102, fact1103, fact1104, fact1105, fact1106, fact1107, fact1108,
    fact1109, fact1110, fact1111⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises658 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterBingHBouquet)) = (fun i ↦ (134415745 : Nat).testBit i.val) :=
  Core.mk_realises 134415745 (dec_true fact1082) (dec_false fact1083) (dec_false fact1084)
    (dec_false fact1085) (dec_false fact1086) (dec_false fact1087) (dec_false fact1088) (dec_true
    fact1089) (dec_true fact1090) (dec_false fact1091) (dec_true fact1092) (dec_false fact1093)
    (dec_false fact1094) (dec_false fact1095) (dec_false fact1096) (dec_false fact1097) (dec_true
    fact1099) (dec_true fact1098) (dec_false fact1100) (dec_false fact1101) (dec_false fact1102)
    (dec_false fact1103) (dec_false fact1104) (dec_false fact1105) (dec_false fact1106) (dec_false
    fact1107) (dec_false fact1108) (dec_true fact1109) (dec_false fact1110) (dec_false fact1111)

/-- Existence of the indicated topological profile. -/
theorem existsRow658 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134415745 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterBingHBouquet)),
    inferInstance, realises658⟩
-- 000000011011111100100000000100: product(left-ray-omega-one, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness739 : (¬(T0Space ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LeftRay) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (NormalSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (PreconnectedSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))
    ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyConnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ)
    ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LeftRay) × (WithTopology
    (ℝ) ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LeftRay) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LeftRay) × (WithTopology
    (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LeftRay) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)))) := ⟨fact1114,
    fact1115, fact1116, fact1117, fact1118, fact1123, fact1125, fact1131, fact1132, fact1134,
    fact1137, fact1138, fact1142, fact1145, fact1146, fact1147, fact1150, fact1151, fact1152,
    fact1153, fact1154, fact1155, fact1159, fact1160, fact1163, fact1164, fact1165, fact1167,
    fact1171, fact1175⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises739 : Core.studyRow ((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)) = (fun i
    ↦ (134544768 : Nat).testBit i.val) :=
  Core.mk_realises 134544768 (dec_false fact1114) (dec_false fact1115) (dec_false fact1116)
    (dec_false fact1117) (dec_false fact1118) (dec_false fact1123) (dec_false fact1125) (dec_true
    fact1131) (dec_true fact1132) (dec_false fact1134) (dec_true fact1137) (dec_true fact1138)
    (dec_true fact1142) (dec_true fact1145) (dec_true fact1146) (dec_true fact1147) (dec_false
    fact1150) (dec_false fact1151) (dec_true fact1152) (dec_false fact1153) (dec_false fact1154)
    (dec_false fact1155) (dec_false fact1159) (dec_false fact1160) (dec_false fact1163) (dec_false
    fact1164) (dec_false fact1165) (dec_true fact1167) (dec_false fact1171) (dec_false fact1175)

/-- Existence of the indicated topological profile. -/
theorem existsRow739 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544768 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LeftRay) × (WithTopology (ℝ) ⊤)), inferInstance, realises739⟩
-- 111000000000000000010000000100: sum(knaster-non-urysohn-bouquet, knaster-non-urysohn-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness744 : (T0Space ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (T1Space
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet)))
    ∧ (T2Space ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(T25Space
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KnasterNonUrysohnBouquet)
    ⊕ (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet)))
    ∧ (¬(CompactSpace ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet))))
    := ⟨fact1176, fact1177, fact1178, fact1179, fact1180, fact1181, fact1182, fact1183, fact1184,
    fact1185, fact1186, fact1187, fact1188, fact1189, fact1190, fact1191, fact1192, fact1193,
    fact1194, fact1195, fact1196, fact1197, fact1198, fact1199, fact1200, fact1201, fact1202,
    fact1203, fact1204, fact1205⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises744 : Core.studyRow ((TopologyByExample.KnasterNonUrysohnBouquet) ⊕
    (TopologyByExample.KnasterNonUrysohnBouquet)) = (fun i ↦ (134742023 : Nat).testBit i.val) :=
  Core.mk_realises 134742023 (dec_true fact1176) (dec_true fact1177) (dec_true fact1178) (dec_false
    fact1179) (dec_false fact1180) (dec_false fact1181) (dec_false fact1182) (dec_false fact1183)
    (dec_false fact1184) (dec_false fact1185) (dec_false fact1186) (dec_false fact1187) (dec_false
    fact1188) (dec_false fact1189) (dec_false fact1190) (dec_false fact1191) (dec_false fact1192)
    (dec_false fact1193) (dec_false fact1194) (dec_true fact1195) (dec_false fact1196) (dec_false
    fact1197) (dec_false fact1198) (dec_false fact1199) (dec_false fact1200) (dec_false fact1201)
    (dec_false fact1202) (dec_true fact1203) (dec_false fact1204) (dec_false fact1205)

/-- Existence of the indicated topological profile. -/
theorem existsRow744 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742023 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterNonUrysohnBouquet) ⊕ (TopologyByExample.KnasterNonUrysohnBouquet)),
    inferInstance, realises744⟩
-- 111111100000000000010000000100: sum(knaster-deleted-plank-bouquet, knaster-deleted-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness749 : (T0Space ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (T1Space
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (T2Space
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (T25Space
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (RegularSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(NormalSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterDeletedPlankBouquet)
    ⊕ (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KnasterDeletedPlankBouquet)
    ⊕ (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)))) := ⟨fact1206, fact1207, fact1208, fact1209,
    fact1210, fact1211, fact1212, fact1213, fact1214, fact1215, fact1216, fact1217, fact1218,
    fact1219, fact1220, fact1221, fact1222, fact1223, fact1224, fact1225, fact1226, fact1227,
    fact1228, fact1229, fact1230, fact1231, fact1232, fact1233, fact1234, fact1235⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises749 : Core.studyRow ((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)) = (fun i ↦ (134742143 : Nat).testBit i.val) :=
  Core.mk_realises 134742143 (dec_true fact1206) (dec_true fact1207) (dec_true fact1208) (dec_true
    fact1209) (dec_true fact1210) (dec_true fact1211) (dec_true fact1212) (dec_false fact1213)
    (dec_false fact1214) (dec_false fact1215) (dec_false fact1216) (dec_false fact1217) (dec_false
    fact1218) (dec_false fact1219) (dec_false fact1220) (dec_false fact1221) (dec_false fact1222)
    (dec_false fact1223) (dec_false fact1224) (dec_true fact1225) (dec_false fact1226) (dec_false
    fact1227) (dec_false fact1228) (dec_false fact1229) (dec_false fact1230) (dec_false fact1231)
    (dec_false fact1232) (dec_true fact1233) (dec_false fact1234) (dec_false fact1235)

/-- Existence of the indicated topological profile. -/
theorem existsRow749 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742143 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterDeletedPlankBouquet) ⊕
    (TopologyByExample.KnasterDeletedPlankBouquet)), inferInstance, realises749⟩
-- 111111110000000000010000000100: sum( knaster-omega-one-tychonoff-bouquet,
--   knaster-omega-one-tychonoff-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness750 : (T0Space ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T1Space
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T2Space
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T25Space
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (RegularSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (NormalSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterOmegaOneTychonoffBouquet)
    ⊕ (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) := ⟨fact1236, fact1237, fact1238,
    fact1239, fact1240, fact1241, fact1242, fact1243, fact1244, fact1245, fact1246, fact1247,
    fact1248, fact1249, fact1250, fact1251, fact1252, fact1253, fact1254, fact1256, fact1257,
    fact1258, fact1259, fact1260, fact1261, fact1262, fact1263, fact1264, fact1265, fact1266⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises750 : Core.studyRow ((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) = (fun i ↦ (134742271 : Nat).testBit
    i.val) :=
  Core.mk_realises 134742271 (dec_true fact1236) (dec_true fact1237) (dec_true fact1238) (dec_true
    fact1239) (dec_true fact1240) (dec_true fact1241) (dec_true fact1242) (dec_true fact1243)
    (dec_false fact1244) (dec_false fact1245) (dec_false fact1246) (dec_false fact1247) (dec_false
    fact1248) (dec_false fact1249) (dec_false fact1250) (dec_false fact1251) (dec_false fact1252)
    (dec_false fact1253) (dec_false fact1254) (dec_true fact1256) (dec_false fact1257) (dec_false
    fact1258) (dec_false fact1259) (dec_false fact1260) (dec_false fact1261) (dec_false fact1262)
    (dec_false fact1263) (dec_true fact1264) (dec_false fact1265) (dec_false fact1266)

/-- Existence of the indicated topological profile. -/
theorem existsRow750 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742271 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterOmegaOneTychonoffBouquet) ⊕
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)), inferInstance, realises750⟩
-- 111111110010000000010000000100: wedge( bernstein-connected-set,
--   knaster-omega-one-tychonoff-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness760 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))) := ⟨fact1267, fact1268, fact1269,
    fact1270, fact1271, fact1272, fact1273, fact1274, fact1275, fact1276, fact1277, fact1278,
    fact1279, fact1280, fact1281, fact1282, fact1284, fact1285, fact1286, fact1287, fact1288,
    fact1289, fact1290, fact1291, fact1292, fact1293, fact1294, fact1295, fact1296, fact1297⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises760 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOneTychonoffBouquet))
    = (fun i ↦ (134743295 : Nat).testBit i.val) :=
  Core.mk_realises 134743295 (dec_true fact1267) (dec_true fact1268) (dec_true fact1269) (dec_true
    fact1270) (dec_true fact1271) (dec_true fact1272) (dec_true fact1273) (dec_true fact1274)
    (dec_false fact1275) (dec_false fact1276) (dec_true fact1277) (dec_false fact1278) (dec_false
    fact1279) (dec_false fact1280) (dec_false fact1281) (dec_false fact1282) (dec_false fact1284)
    (dec_false fact1285) (dec_false fact1286) (dec_true fact1287) (dec_false fact1288) (dec_false
    fact1289) (dec_false fact1290) (dec_false fact1291) (dec_false fact1292) (dec_false fact1293)
    (dec_false fact1294) (dec_true fact1295) (dec_false fact1296) (dec_false fact1297)

/-- Existence of the indicated topological profile. -/
theorem existsRow760 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743295 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)), inferInstance, realises760⟩
-- 111111111010000000010000000100: wedge(bing-h-bernstein-space, knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness761 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) := ⟨fact1303, fact1304, fact1305,
    fact1312, fact1313, fact1315, fact1316, fact1317, fact1318, fact1320, fact1324, fact1325,
    fact1326, fact1330, fact1331, fact1332, fact1334, fact1335, fact1336, fact1338, fact1339,
    fact1340, fact1341, fact1342, fact1343, fact1344, fact1345, fact1349, fact1350, fact1351⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises761 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) =
    (fun i ↦ (134743551 : Nat).testBit i.val) :=
  Core.mk_realises 134743551 (dec_true fact1303) (dec_true fact1304) (dec_true fact1305) (dec_true
    fact1312) (dec_true fact1313) (dec_true fact1315) (dec_true fact1316) (dec_true fact1317)
    (dec_true fact1318) (dec_false fact1320) (dec_true fact1324) (dec_false fact1325) (dec_false
    fact1326) (dec_false fact1330) (dec_false fact1331) (dec_false fact1332) (dec_false fact1334)
    (dec_false fact1335) (dec_false fact1336) (dec_true fact1338) (dec_false fact1339) (dec_false
    fact1340) (dec_false fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false fact1344)
    (dec_false fact1345) (dec_true fact1349) (dec_false fact1350) (dec_false fact1351)

/-- Existence of the indicated topological profile. -/
theorem existsRow761 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743551 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)), inferInstance, realises761⟩
-- 111000000010000011010000000100: knaster-non-urysohn-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness794 : (T0Space TopologyByExample.KnasterNonUrysohnBouquet) ∧ (T1Space
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (T2Space
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (¬(T25Space
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(RegularSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(NormalSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterNonUrysohnBouquet) ∧ (¬(CompactSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterNonUrysohnBouquet)) := ⟨fact228, fact225, fact224, fact238, fact239,
    fact411, fact240, fact241, fact244, fact414, fact250, fact254, fact416, fact278, fact419,
    fact421, fact249, fact248, fact253, fact424, fact280, fact427, fact429, fact431, fact279,
    fact435, fact437, fact825, fact281, fact284⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises794 : Core.studyRow (TopologyByExample.KnasterNonUrysohnBouquet) = (fun i ↦
    (134939655 : Nat).testBit i.val) :=
  Core.mk_realises 134939655 (dec_true fact228) (dec_true fact225) (dec_true fact224) (dec_false
    fact238) (dec_false fact239) (dec_false fact411) (dec_false fact240) (dec_false fact241)
    (dec_false fact244) (dec_false fact414) (dec_true fact250) (dec_false fact254) (dec_false
    fact416) (dec_false fact278) (dec_false fact419) (dec_false fact421) (dec_true fact249)
    (dec_true fact248) (dec_false fact253) (dec_true fact424) (dec_false fact280) (dec_false
    fact427) (dec_false fact429) (dec_false fact431) (dec_false fact279) (dec_false fact435)
    (dec_false fact437) (dec_true fact825) (dec_false fact281) (dec_false fact284)

/-- Existence of the indicated topological profile. -/
theorem existsRow794 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939655 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterNonUrysohnBouquet), inferInstance, realises794⟩
-- 111111000010000011010000000100: knaster-deleted-corkscrew-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness798 : (T0Space TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (T1Space
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (T2Space
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (T25Space
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KnasterDeletedCorkscrewBouquet)
    ∧ (RegularSpace TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(NormalSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KnasterDeletedCorkscrewBouquet)
    ∧ (¬(CompactSpace TopologyByExample.KnasterDeletedCorkscrewBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet)) := ⟨fact71, fact64, fact63, fact62, fact61,
    fact77, fact68, fact81, fact83, fact85, fact88, fact94, fact99, fact101, fact104, fact103,
    fact87, fact67, fact110, fact458, fact113, fact115, fact69, fact118, fact97, fact122, fact124,
    fact1352, fact127, fact121⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises798 : Core.studyRow (TopologyByExample.KnasterDeletedCorkscrewBouquet) = (fun i ↦
    (134939711 : Nat).testBit i.val) :=
  Core.mk_realises 134939711 (dec_true fact71) (dec_true fact64) (dec_true fact63) (dec_true
    fact62) (dec_true fact61) (dec_true fact77) (dec_false fact68) (dec_false fact81) (dec_false
    fact83) (dec_false fact85) (dec_true fact88) (dec_false fact94) (dec_false fact99) (dec_false
    fact101) (dec_false fact104) (dec_false fact103) (dec_true fact87) (dec_true fact67) (dec_false
    fact110) (dec_true fact458) (dec_false fact113) (dec_false fact115) (dec_false fact69)
    (dec_false fact118) (dec_false fact97) (dec_false fact122) (dec_false fact124) (dec_true
    fact1352) (dec_false fact127) (dec_false fact121)

/-- Existence of the indicated topological profile. -/
theorem existsRow798 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939711 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterDeletedCorkscrewBouquet), inferInstance, realises798⟩
-- 111111100010000011010000000100: knaster-deleted-plank-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness799 : (T0Space TopologyByExample.KnasterDeletedPlankBouquet) ∧ (T1Space
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (T2Space
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (T25Space
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (RegularSpace
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (¬(NormalSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterDeletedPlankBouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KnasterDeletedPlankBouquet) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(DiscreteTopology TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.KnasterDeletedPlankBouquet))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KnasterDeletedPlankBouquet) ∧
    (¬(CompactSpace TopologyByExample.KnasterDeletedPlankBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterDeletedPlankBouquet)) := ⟨fact474, fact471, fact470, fact480, fact482,
    fact479, fact478, fact486, fact488, fact490, fact494, fact499, fact504, fact508, fact507,
    fact511, fact493, fact492, fact498, fact506, fact517, fact519, fact521, fact523, fact502,
    fact527, fact529, fact593, fact496, fact526⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises799 : Core.studyRow (TopologyByExample.KnasterDeletedPlankBouquet) = (fun i ↦
    (134939775 : Nat).testBit i.val) :=
  Core.mk_realises 134939775 (dec_true fact474) (dec_true fact471) (dec_true fact470) (dec_true
    fact480) (dec_true fact482) (dec_true fact479) (dec_true fact478) (dec_false fact486)
    (dec_false fact488) (dec_false fact490) (dec_true fact494) (dec_false fact499) (dec_false
    fact504) (dec_false fact508) (dec_false fact507) (dec_false fact511) (dec_true fact493)
    (dec_true fact492) (dec_false fact498) (dec_true fact506) (dec_false fact517) (dec_false
    fact519) (dec_false fact521) (dec_false fact523) (dec_false fact502) (dec_false fact527)
    (dec_false fact529) (dec_true fact593) (dec_false fact496) (dec_false fact526)

/-- Existence of the indicated topological profile. -/
theorem existsRow799 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939775 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterDeletedPlankBouquet), inferInstance, realises799⟩
-- 111111110010000011010000000100: knaster-omega-one-tychonoff-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness800 : (T0Space TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (T1Space
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (T2Space
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (T25Space
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (RegularSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (NormalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet)
    ∧ (¬(CompactSpace TopologyByExample.KnasterOmegaOneTychonoffBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet)) := ⟨fact892, fact598, fact597, fact897,
    fact896, fact609, fact608, fact606, fact613, fact615, fact619, fact622, fact624, fact626,
    fact628, fact1061, fact618, fact617, fact621, fact1255, fact1067, fact1069, fact1072, fact1074,
    fact639, fact906, fact913, fact646, fact649, fact648⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises800 : Core.studyRow (TopologyByExample.KnasterOmegaOneTychonoffBouquet) = (fun i ↦
    (134939903 : Nat).testBit i.val) :=
  Core.mk_realises 134939903 (dec_true fact892) (dec_true fact598) (dec_true fact597) (dec_true
    fact897) (dec_true fact896) (dec_true fact609) (dec_true fact608) (dec_true fact606) (dec_false
    fact613) (dec_false fact615) (dec_true fact619) (dec_false fact622) (dec_false fact624)
    (dec_false fact626) (dec_false fact628) (dec_false fact1061) (dec_true fact618) (dec_true
    fact617) (dec_false fact621) (dec_true fact1255) (dec_false fact1067) (dec_false fact1069)
    (dec_false fact1072) (dec_false fact1074) (dec_false fact639) (dec_false fact906) (dec_false
    fact913) (dec_true fact646) (dec_false fact649) (dec_false fact648)

/-- Existence of the indicated topological profile. -/
theorem existsRow800 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134939903 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterOmegaOneTychonoffBouquet), inferInstance, realises800⟩
-- 111111111010000011010000000100: wedge(knaster-bing-h-bouquet, knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness801 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) := ⟨fact1353, fact1354, fact1355,
    fact1356, fact1357, fact1358, fact1359, fact1360, fact1361, fact1362, fact1363, fact1364,
    fact1365, fact1366, fact1367, fact1368, fact1370, fact1369, fact1371, fact1372, fact1373,
    fact1374, fact1375, fact1376, fact1377, fact1378, fact1379, fact1380, fact1381, fact1382⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises801 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterBingHBouquet) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) =
    (fun i ↦ (134940159 : Nat).testBit i.val) :=
  Core.mk_realises 134940159 (dec_true fact1353) (dec_true fact1354) (dec_true fact1355) (dec_true
    fact1356) (dec_true fact1357) (dec_true fact1358) (dec_true fact1359) (dec_true fact1360)
    (dec_true fact1361) (dec_false fact1362) (dec_true fact1363) (dec_false fact1364) (dec_false
    fact1365) (dec_false fact1366) (dec_false fact1367) (dec_false fact1368) (dec_true fact1370)
    (dec_true fact1369) (dec_false fact1371) (dec_true fact1372) (dec_false fact1373) (dec_false
    fact1374) (dec_false fact1375) (dec_false fact1376) (dec_false fact1377) (dec_false fact1378)
    (dec_false fact1379) (dec_true fact1380) (dec_false fact1381) (dec_false fact1382)

/-- Existence of the indicated topological profile. -/
theorem existsRow801 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134940159 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterBingHBouquet)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)), inferInstance, realises801⟩
-- 100000000000010000000001000100: sum(khalimsky-omega-one, left-ray-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness849 : (T0Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay))))
    ∧ (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)))) := ⟨fact1383, fact1384,
    fact1385, fact1386, fact1387, fact1388, fact1389, fact1390, fact1391, fact1392, fact1394,
    fact1395, fact1396, fact1397, fact1398, fact1399, fact1400, fact1403, fact1404, fact1405,
    fact1406, fact1407, fact1408, fact1410, fact1411, fact1412, fact1413, fact1414, fact1415,
    fact1416⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises849 : Core.studyRow ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.LeftRay)) = (fun i ↦ (142614529 : Nat).testBit i.val) :=
  Core.mk_realises 142614529 (dec_true fact1383) (dec_false fact1384) (dec_false fact1385)
    (dec_false fact1386) (dec_false fact1387) (dec_false fact1388) (dec_false fact1389) (dec_false
    fact1390) (dec_false fact1391) (dec_false fact1392) (dec_false fact1394) (dec_false fact1395)
    (dec_false fact1396) (dec_true fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false
    fact1400) (dec_false fact1403) (dec_false fact1404) (dec_false fact1405) (dec_false fact1406)
    (dec_false fact1407) (dec_false fact1408) (dec_true fact1410) (dec_false fact1411) (dec_false
    fact1412) (dec_false fact1413) (dec_true fact1414) (dec_false fact1415) (dec_false fact1416)

/-- Existence of the indicated topological profile. -/
theorem existsRow849 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142614529 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.LeftRay)), inferInstance,
    realises849⟩
-- 100000000000011000000001000100: sum(khalimsky-line, left-ray-omega-one)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08
