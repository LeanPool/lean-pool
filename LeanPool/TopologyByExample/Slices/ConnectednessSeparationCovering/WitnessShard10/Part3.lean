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
import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
public import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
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
import LeanPool.TopologyByExample.Theorems.TangentDiscArcs
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UpperPlaneMetacompactExamples
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

private theorem fact2281 : ¬(IndiscreteTopology (sp50)) :=
  propLogic0 _ _ fact2280 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(RegularSpace (sp50)) :=
  propLogic9 _ _ _ fact2271 fact2281 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(CompletelyRegularSpace (sp50)) :=
  propLogic2 _ _ _ fact2274 fact2281 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp50)))

private theorem fact2284 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.OmegaOne) :=
  propLogic1 _ _ fact850 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2285 : ¬(TopologyByExample.UltraconnectedSpace (ℕ →
    (TopologyByExample.OmegaOne))) :=
  propLogic13 _ _ fact2284 («conditional_rule.countable-power-ultraconnected» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2286 : ¬(TopologyByExample.UltraconnectedSpace (sp50)) :=
  propLogic23 _ _ fact2285 («conditional_rule.closed-extension-ultraconnected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(NormalSpace (sp50)) :=
  propLogic8 _ _ _ fact2274 fact2286 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp50)))

private theorem fact2288 : ¬(LocallyPathConnectedSpace (ℕ → (TopologyByExample.OmegaOne))) :=
  propLogic19 _ _ _ fact850 («conditional_rule.countable-power-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2289 : ¬(TopologyByExample.HereditarilyConnectedSpace (ℕ →
    (TopologyByExample.OmegaOne))) :=
  propLogic0 _ _ fact2288 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

private theorem fact2290 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp50)) :=
  propLogic23 _ _ fact2289 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic2 _ _ _ fact2271 fact2290 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic1 _ _ fact2291 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp50)))

private theorem fact2293 : TotallyDisconnectedSpace (ℕ → (TopologyByExample.OmegaOne)) :=
  propLogic14 _ _ Shared03.fact1168 («conditional_rule.countable-power-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : TopologyByExample.HasDispersionPoint (sp50) :=
  propLogic64 _ _ fact2293 («conditional_rule.closed-extension-dispersion-point» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : TopologyByExample.BiconnectedSpace (sp50) :=
  propLogic3 _ _ fact2294 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic12 _ _ _ fact2295 fact2269 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : LocallyPathConnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : LocallyConnectedSpace (sp50) :=
  propLogic3 _ _ fact2297 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp50)))

private theorem fact2299 : ¬(WeaklyLocallyCompactSpace (ℕ → (TopologyByExample.OmegaOne))) :=
  propLogic225 _ _ Shared03.fact1159 («conditional_rule.countable-power-weakly-locally-compact» (X
    := (TopologyByExample.OmegaOne)))

private theorem fact2300 : ¬(WeaklyLocallyCompactSpace (sp50)) :=
  propLogic23 _ _ fact2299 («conditional_rule.closed-extension-weakly-locally-compact» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ¬(DiscreteTopology (sp50)) :=
  propLogic0 _ _ fact2300 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic9 _ _ _ fact2295 fact2301 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic10 _ _ _ fact2297 fact2301 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic9 _ _ _ fact2264 fact2301 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic1 _ _ fact2272 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp50)))

private theorem fact2306 : SeqCompactSpace TopologyByExample.OmegaOne := by
  infer_instance

private theorem fact2307 : SeqCompactSpace (ℕ → (TopologyByExample.OmegaOne)) :=
  propLogic14 _ _ fact2306 («conditional_rule.countable-power-sequentially-compact» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2308 : CountablyCompactSpace (ℕ → (TopologyByExample.OmegaOne)) :=
  propLogic3 _ _ fact2307 (fun _ ↦
    «conditional_rule.sequentially-compact-implies-countably-compact» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

private theorem fact2309 : CountablyCompactSpace (sp50) :=
  propLogic26 _ _ fact2308 («conditional_rule.closed-extension-countably-compact» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

private theorem fact2310 : ¬(CompactSpace (ℕ → (TopologyByExample.OmegaOne))) :=
  propLogic13 _ _ Shared03.fact1159 («conditional_rule.countable-power-compact» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(CompactSpace (sp50)) :=
  propLogic23 _ _ fact2310 («conditional_rule.closed-extension-compact» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(ParacompactSpace (sp50)) :=
  propLogic10 _ _ _ fact2309 fact2311 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic9 _ _ _ fact2298 fact2312 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X := (sp50)))

private theorem fact2314 : ¬(TopologyByExample.ScatteredSpace (ℕ → (TopologyByExample.OmegaOne))) :=
  propLogic16 _ _ Shared01.fact551 («conditional_rule.countable-power-scattered» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic23 _ _ fact2314 («conditional_rule.closed-extension-scattered» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

private theorem fact2316 : TopologicalSpace.SeparableSpace (sp50) :=
  propLogic25 _ («conditional_rule.closed-extension-separable» (X := (ℕ →
    (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic38 _ _ _ fact2316 fact2280 (fun _ _ ↦
    «conditional_rule.separable-metrizable-implies-second-countable» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic0 _ _ fact2317 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp50)))

private theorem fact2319 : TopologyByExample.CountablyParacompactSpace (sp50) :=
  propLogic4 _ _ fact2309 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic3 _ _ fact2319 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : T0Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact570 Shared03.fact1152 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : T1Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact551 Shared03.fact1165 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : T2Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact548 Shared03.fact1141 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : T25Space (sp45) :=
  propLogic138 _ _ _ Shared00.fact573 Shared03.fact1173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : TopologyByExample.FunctionallyHausdorffSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact559 Shared03.fact1153
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : RegularSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact566 Shared03.fact1143 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : CompletelyRegularSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact553 Shared03.fact1144 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : NormalSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact549 Shared03.fact1157 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : CompletelyNormalSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact546 Shared03.fact1156 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic97 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

private theorem condition2331 : Nonempty TopologyByExample.KnasterKuratowskiFan := by
  have h5219 : Nonempty TopologyByExample.KnasterKuratowskiFan := inferInstance
  exact h5219

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(PreconnectedSpace (sp45)) :=
  have _h5220 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition2331
  have _h5221 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h5224 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition2331
  have _h5225 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact2333 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(LocallyConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact537 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact562 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact563 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2332 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact2338 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h5240 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition2331
  have _h5241 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : TopologyByExample.TotallyPathDisconnectedSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact550 Shared03.fact1170
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact571 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact572 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact575 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact568 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(DiscreteTopology (sp45)) :=
  propLogic100 _ _ _ Shared00.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic97 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact543 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared00.fact556 Shared03.fact1149
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(CompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared00.fact542 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(ParacompactSpace (sp45)) :=
  propLogic97 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : CompletelyNormalSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact676 Shared03.fact1156 («conditional_rule.sum-completely-normal»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(PreconnectedSpace (sp72)) :=
  have _h5268 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5269 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h5272 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5273 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2354 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(LocallyConnectedSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(LocallyPathConnectedSpace (sp72)) :=
  propLogic93 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact2353 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact2359 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h5288 : Nonempty (WithTopology Bool ⊤) := condition12
  have _h5289 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : T0Space (sp74) :=
  propLogic138 _ _ _ Shared03.fact1152 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : T1Space (sp74) :=
  propLogic138 _ _ _ Shared03.fact1165 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : T2Space (sp74) :=
  propLogic138 _ _ _ Shared03.fact1141 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : T25Space (sp74) :=
  propLogic138 _ _ _ Shared03.fact1173 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : TopologyByExample.FunctionallyHausdorffSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1153 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : RegularSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1143 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : CompletelyRegularSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1144 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : NormalSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1157 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : CompletelyNormalSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1156 Shared03.fact1052 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic100 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

private theorem condition2373 : Nonempty ℚ := by
  have h5315 : Nonempty ℚ := inferInstance
  exact h5315

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(PreconnectedSpace (sp74)) :=
  have _h5314 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h5316 : Nonempty ℚ := condition2373
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  have _h5319 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h5320 : Nonempty ℚ := condition2373
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact2375 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(LocallyConnectedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(LocallyPathConnectedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic100 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic0 _ _ fact2374 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact2380 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h5335 : Nonempty TopologyByExample.OmegaOne := condition44
  have _h5336 : Nonempty ℚ := condition2373
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : TopologyByExample.TotallyPathDisconnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1170 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : TotallyDisconnectedSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1168 Shared03.fact786
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : TotallySeparatedSpace (sp74) :=
  propLogic138 _ _ _ Shared01.fact570 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ZeroDimensionalSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1196 Shared03.fact783 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(DiscreteTopology (sp74)) :=
  propLogic100 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic100 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic100 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic138 _ _ _ Shared03.fact1149 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(CompactSpace (sp74)) :=
  propLogic100 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(ParacompactSpace (sp74)) :=
  propLogic100 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : T0Space (sp56) :=
  propLogic138 _ _ _ Shared03.fact533 Shared03.fact1152 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(T1Space (sp56)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(T2Space (sp56)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(T25Space (sp56)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(RegularSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(NormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(PreconnectedSpace (sp56)) :=
  have _h5381 : Nonempty TopologyByExample.KhalimskyLine := condition462
  have _h5382 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h5385 : Nonempty TopologyByExample.KhalimskyLine := condition462
  have _h5386 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2405 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(LocallyConnectedSpace (sp56)) :=
  propLogic97 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic97 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact2404 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact2410 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h5401 : Nonempty TopologyByExample.KhalimskyLine := condition462
  have _h5402 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : TopologyByExample.ScatteredSpace (sp56) :=
  propLogic138 _ _ _ Shared03.fact516 Shared03.fact1151 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(DiscreteTopology (sp56)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic138 _ _ _ Shared03.fact537 Shared03.fact1149
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(CompactSpace (sp56)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(ParacompactSpace (sp56)) :=
  propLogic97 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : T0Space (sp14) :=
  propLogic178 _ _ Shared01.fact598 Shared01.fact598 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(T1Space (sp14)) :=
  propLogic179 _ _ Shared01.fact600 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(T2Space (sp14)) :=
  propLogic179 _ _ Shared01.fact601 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(T25Space (sp14)) :=
  propLogic179 _ _ Shared01.fact605 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact590 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(RegularSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact596 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact581 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : NormalSpace (sp14) :=
  propLogic178 _ _ fact683 fact683 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact577 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact592 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(PreconnectedSpace (sp14)) :=
  have _h5447 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h5448 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  have _h5451 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h5452 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic0 _ _ fact2435 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : LocallyConnectedSpace (sp14) :=
  propLogic178 _ _ Shared01.fact574 Shared01.fact574 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact575 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic179 _ _ fact693 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic0 _ _ fact2434 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic8 _ _ _ fact2437 fact2435 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  have _h5467 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  have _h5468 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact603 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact602 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact604 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact587 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : TopologyByExample.ScatteredSpace (sp14) :=
  propLogic178 _ _ Shared01.fact597 Shared01.fact597 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(DiscreteTopology (sp14)) :=
  propLogic179 _ _ Shared01.fact588 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact593 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact576 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic178 _ _ Shared01.fact586 Shared01.fact586 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(CompactSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact573 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(ParacompactSpace (sp14)) :=
  propLogic179 _ _ Shared01.fact594 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2454 : T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic26 _ _ Shared01.fact598 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : T0Space (sp19) :=
  propLogic138 _ _ _ Shared01.fact860 fact2454 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2456 : ¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5498 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(T1Space (sp19)) :=
  propLogic97 _ _ _ fact2456 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2458 : ¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5503 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(T2Space (sp19)) :=
  propLogic97 _ _ _ fact2458 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2460 : ¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic1 _ _ fact2458 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(T25Space (sp19)) :=
  propLogic97 _ _ _ fact2460 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2462 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic0 _ _ fact2460 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic97 _ _ _ fact2462 («conditional_rule.sum-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2464 : ¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5516 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(RegularSpace (sp19)) :=
  propLogic97 _ _ _ fact2464 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2466 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic0 _ _ fact2464 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic97 _ _ _ fact2466 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2468 : TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic26 _ _ Shared01.fact578 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2469 : NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic3 _ _ fact2468 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : NormalSpace (sp19) :=
  propLogic138 _ _ _ Shared00.fact283 fact2469 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2471 : PreirreducibleSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2472 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ Shared01.fact577 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2473 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic23 _ _ fact2472 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2474 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic2 _ _ _ fact2471 fact2473 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic97 _ _ _ fact2474 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2476 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5541 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic97 _ _ _ fact2476 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2478 : ExtremallyDisconnected (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic3 _ _ fact2471 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2479 : ExtremallyDisconnected (sp19) :=
  propLogic138 _ _ _ Shared00.fact278 fact2478 («conditional_rule.sum-extremally-disconnected» (X
    := (Bool)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2480 : ¬(PreirreducibleSpace (sp19)) :=
  propLogic169 _ _ _ Shared00.fact279 («conditional_rule.sum-hyperconnected-summands» (X := (Bool))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(PreconnectedSpace (sp19)) :=
  propLogic12 _ _ _ fact2479 fact2480 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X := (sp19)))

private theorem fact2482 : TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic26 _ _ Shared01.fact597 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : TopologyByExample.ScatteredSpace (sp19) :=
  propLogic138 _ _ _ Shared01.fact859 fact2482 («conditional_rule.sum-scattered» (X := (Bool)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic169 _ _ _ Shared00.fact80 («conditional_rule.sum-strongly-connected-summands» (X :=
    (Bool)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic8 _ _ _ fact2483 fact2484 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic0 _ _ fact2485 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp19)))

private theorem fact2487 : LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2488 : LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic3 _ _ fact2487 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : LocallyConnectedSpace (sp19) :=
  propLogic138 _ _ _ Shared00.fact281 fact2488 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : LocallyPathConnectedSpace (sp19) :=
  propLogic138 _ _ _ Shared00.fact282 fact2487 («conditional_rule.sum-locally-path-connected» (X :=
    (Bool)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2491 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5572 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic97 _ _ _ fact2491 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic8 _ _ _ fact2489 fact2484 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic8 _ _ _ fact2489 fact2484 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp19)))

private theorem fact2495 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic1 _ _ fact2456 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic97 _ _ _ fact2495 («conditional_rule.sum-totally-path-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2497 : ¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5585 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic97 _ _ _ fact2497 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2499 : ¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5590 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic97 _ _ _ fact2499 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2501 : ¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  have _h5595 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic97 _ _ _ fact2501 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2503 : ¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic0 _ _ fact2501 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(DiscreteTopology (sp19)) :=
  propLogic97 _ _ _ fact2503 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2505 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic0 _ _ fact2458 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic97 _ _ _ fact2505 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2507 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic0 _ _ fact2505 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic97 _ _ _ fact2507 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2509 : CountablyCompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic26 _ _ Shared01.fact584 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem fact2510 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic4 _ _ fact2509 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2511 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) :=
  propLogic3 _ _ fact2510 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic138 _ _ _ Shared00.fact277 fact2511 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2513 : ¬(CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic23 _ _ Shared01.fact573 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(CompactSpace (sp19)) :=
  propLogic97 _ _ _ fact2513 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

private theorem fact2515 : ¬(ParacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) :=
  propLogic10 _ _ _ fact2509 fact2513 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(ParacompactSpace (sp19)) :=
  propLogic97 _ _ _ fact2515 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : T0Space (sp23) :=
  propLogic5 _ _ _ Shared03.fact901 Shared01.fact598 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

private theorem condition2518 : Nonempty TopologyByExample.KhalimskyOmegaOne := by
  have h5629 : Nonempty TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h5629

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(T1Space (sp23)) :=
  have _h5630 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5631 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact532 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(T2Space (sp23)) :=
  have _h5634 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5635 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact524 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(T25Space (sp23)) :=
  have _h5638 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5639 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact534 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  have _h5642 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5643 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact522 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(RegularSpace (sp23)) :=
  have _h5646 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5647 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact528 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(CompletelyRegularSpace (sp23)) :=
  have _h5650 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5651 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact515 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(NormalSpace (sp23)) :=
  have _h5654 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic28 _ _ Shared03.fact877 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(CompletelyNormalSpace (sp23)) :=
  have _h5657 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic28 _ _ Shared03.fact878 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(PerfectlyNormalSpace (sp23)) :=
  have _h5660 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic28 _ _ Shared00.fact527 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : PreconnectedSpace (sp23) :=
  propLogic5 _ _ _ Shared03.fact886 Shared01.fact583 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  have _h5665 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5666 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared03.fact887 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic0 _ _ fact2529 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : LocallyConnectedSpace (sp23) :=
  propLogic5 _ _ _ Shared03.fact891 Shared01.fact574 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(LocallyPathConnectedSpace (sp23)) :=
  have _h5673 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5674 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared03.fact888 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic0 _ _ fact2532 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic167 _ _ _ Shared00.fact521 Shared01.fact589
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact2534 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : TopologyByExample.StronglyConnectedSpace (sp23) :=
  propLogic5 _ _ _ Shared00.fact513 Shared01.fact579 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  have _h5685 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5686 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact530 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallyDisconnectedSpace (sp23)) :=
  have _h5689 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5690 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact531 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallySeparatedSpace (sp23)) :=
  have _h5693 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5694 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact533 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(ZeroDimensionalSpace (sp23)) :=
  have _h5697 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5698 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact519 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : TopologyByExample.ScatteredSpace (sp23) :=
  propLogic5 _ _ _ Shared03.fact869 Shared01.fact597 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(DiscreteTopology (sp23)) :=
  have _h5703 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic28 _ _ Shared00.fact520 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  have _h5706 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5707 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact525 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  have _h5710 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5711 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic100 _ _ _ Shared00.fact509 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic99 _ _ _ _ _ Shared00.fact504 Shared01.fact586
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(CompactSpace (sp23)) :=
  have _h5716 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  have _h5717 : Nonempty TopologyByExample.OmegaOneTailKhalimskyOmegaOne := condition687
  propLogic97 _ _ _ Shared01.fact573 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(ParacompactSpace (sp23)) :=
  have _h5720 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2518
  propLogic28 _ _ Shared01.fact594 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic8 _ _ _ Shared01.fact597 Shared01.fact589 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) :=
  propLogic1 _ _ Shared01.fact572 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : T0Space (sp63) :=
  propLogic26 _ _ Shared03.fact1152 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(T1Space (sp63)) :=
  have _h5729 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(T2Space (sp63)) :=
  have _h5732 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(T25Space (sp63)) :=
  propLogic1 _ _ fact2552 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic0 _ _ fact2553 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(RegularSpace (sp63)) :=
  have _h5739 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic0 _ _ fact2555 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(NormalSpace (sp63)) :=
  have _h5744 : Nontrivial TopologyByExample.OmegaOne := condition2266
  propLogic24 _ _ Shared03.fact1165 («conditional_rule.closed-extension-not-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic0 _ _ fact2557 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h5749 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : PreconnectedSpace (sp63) :=
  propLogic3 _ _ fact2560 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  have _h5756 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : LocallyPathConnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : LocallyConnectedSpace (sp63) :=
  propLogic3 _ _ fact2563 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  have _h5763 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : TopologyByExample.HasDispersionPoint (sp63) :=
  propLogic64 _ _ Shared03.fact1168 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : TopologyByExample.BiconnectedSpace (sp63) :=
  propLogic3 _ _ fact2566 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

private theorem fact2568 : PreirreducibleSpace (sp63) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : TopologyByExample.StronglyConnectedSpace (sp63) :=
  propLogic4 _ _ fact2568 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic1 _ _ fact2551 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h5776 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h5779 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h5782 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TopologyByExample.ScatteredSpace (sp63) :=
  propLogic26 _ _ Shared03.fact1151 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact2573 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2552 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2576 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

private theorem fact2578 : CountablyCompactSpace (sp63) :=
  propLogic26 _ _ Shared03.fact1147 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2579 : TopologyByExample.CountablyParacompactSpace (sp63) :=
  propLogic4 _ _ fact2578 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic3 _ _ fact2579 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(CompactSpace (sp63)) :=
  propLogic23 _ _ Shared03.fact1159 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(ParacompactSpace (sp63)) :=
  propLogic10 _ _ _ fact2578 fact2581 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOne) :=
  propLogic53 _ _ _ _ Shared03.fact1142 Shared03.fact1141 Shared01.fact551 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.OmegaOne) :=
  propLogic1 _ _ fact2583 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(T0Space (sp73)) :=
  propLogic68 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(T1Space (sp73)) :=
  propLogic68 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(T2Space (sp73)) :=
  propLogic93 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(T25Space (sp73)) :=
  propLogic93 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(RegularSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(NormalSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

private theorem condition2595 : Nonempty (CofiniteTopology ℕ) := by
  have h5829 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h5829
  have h5828 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h5829
    exact (inferInstance))
  exact h5828

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(PreconnectedSpace (sp73)) :=
  have _h5827 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h5830 : Nonempty (CofiniteTopology ℕ) := condition2595
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h5833 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h5834 : Nonempty (CofiniteTopology ℕ) := condition2595
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2597 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : LocallyConnectedSpace (sp73) :=
  propLogic137 _ _ _ fact332 Shared02.fact199 («conditional_rule.sum-locally-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(LocallyPathConnectedSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact2596 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic8 _ _ _ fact2599 fact2597 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h5849 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h5850 : Nonempty (CofiniteTopology ℕ) := condition2595
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic68 _ _ _ Shared03.fact714 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(DiscreteTopology (sp73)) :=
  propLogic93 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic93 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic137 _ _ _ Shared03.fact690 Shared02.fact191
    («conditional_rule.sum-countably-metacompact» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(CompactSpace (sp73)) :=
  propLogic68 _ _ _ Shared03.fact673 («conditional_rule.sum-compact» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ParacompactSpace (sp73) :=
  propLogic137 _ _ _ Shared03.fact700 Shared02.fact200 («conditional_rule.sum-paracompact» (X := (ℕ
    × WithTopology Bool ⊤)) (Y := (CofiniteTopology ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(T0Space (sp21)) :=
  propLogic97 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(T1Space (sp21)) :=
  propLogic97 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(T2Space (sp21)) :=
  propLogic97 _ _ _ Shared03.fact712 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(T25Space (sp21)) :=
  propLogic97 _ _ _ Shared03.fact716 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact692 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(RegularSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact835 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact812 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : NormalSpace (sp21) :=
  propLogic138 _ _ _ Shared02.fact831 Shared03.fact697 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact834 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic170 _ _ _ Shared03.fact708 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(PreconnectedSpace (sp21)) :=
  propLogic8 _ _ _ fact325 fact2625 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(TopologyByExample.PathPreconnectedSpace (sp21)) :=
  propLogic1 _ _ fact2626 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(DiscreteTopology (sp21)) :=
  propLogic97 _ _ _ Shared03.fact691 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact2629 : ¬(Subsingleton (sp21)) :=
  propLogic1 _ _ fact2628 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic12 _ _ _ fact325 fact2629 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact693 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic196 _ _ _ fact2616 fact311 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp21)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic8 _ _ _ fact333 fact337 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact714 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact713 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact715 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact847 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact706 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact694 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact674 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic138 _ _ _ Shared02.fact815 Shared03.fact690
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(CompactSpace (sp21)) :=
  propLogic97 _ _ _ Shared03.fact673 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ParacompactSpace (sp21) :=
  propLogic138 _ _ _ Shared02.fact832 Shared03.fact700 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact2644 : TopologyByExample.HasClosedPoint (sp3) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(T0Space (sp1)) :=
  propLogic47 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(T1Space (sp1)) :=
  propLogic1 _ _ fact2645 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic45 _ _ _ fact2644 fact2647 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic24 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(T2Space (sp1)) :=
  propLogic10 _ _ _ fact2648 fact2649 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(T25Space (sp1)) :=
  propLogic1 _ _ fact2650 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic0 _ _ fact2651 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(RegularSpace (sp3)) :=
  propLogic32 _ _ fact2621 («conditional_rule.uniform-cone-regular-reflection» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(RegularSpace (sp1)) :=
  propLogic46 _ _ _ fact2644 fact2653 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic107 _ _ fact2622 («conditional_rule.uniform-cone-completely-regular» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic44 _ _ _ fact2644 fact2655 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp3)))

private theorem fact2657 : TopologyByExample.CountablyParacompactSpace (ℕ × WithTopology Bool ⊤) :=
  have _h5960 : Nonempty ℕ := condition293
  propLogic61 _ _ _ Shared03.fact669 Shared03.fact1179
    («conditional_rule.product-with-discrete-first-factor-countably-paracompact» (X := (ℕ)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact2658 : TopologyByExample.CountablyParacompactSpace (sp21) :=
  propLogic138 _ _ _ Shared02.fact814 fact2657 («conditional_rule.sum-countably-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) (Y := (ℕ × WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : NormalSpace (sp3) :=
  propLogic80 _ _ _ fact2623 fact2658 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : NormalSpace (sp1) :=
  propLogic45 _ _ _ fact2644 fact2659 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic32 _ _ fact311 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic44 _ _ _ fact2644 fact2661 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic13 _ _ fact2624 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic46 _ _ _ fact2644 fact2663 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : PreconnectedSpace (sp3) :=
  propLogic3 _ _ fact2647 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : PreconnectedSpace (sp1) :=
  propLogic43 _ _ _ fact2644 fact2665 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : LocallyConnectedSpace (sp3) :=
  propLogic4 _ _ fact333 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : LocallyConnectedSpace (sp1) :=
  propLogic45 _ _ _ fact2644 fact2667 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic32 _ _ fact337 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic46 _ _ _ fact2644 fact2669
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic47 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic24 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact2672 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic47 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic47 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic0 _ _ fact2675 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic1 _ _ fact2650 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic47 _ _ fact2644 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic0 _ _ fact2645 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp1)))

private theorem fact2680 : ¬(WeaklyLocallyCompactSpace (sp3)) :=
  propLogic107 _ _ fact2642 («conditional_rule.uniform-cone-weakly-locally-compact» (X := (sp21)))

private theorem fact2681 : ¬(WeaklyLocallyCompactSpace (sp1)) :=
  propLogic46 _ _ _ fact2644 fact2680
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(DiscreteTopology (sp1)) :=
  propLogic0 _ _ fact2681 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic0 _ _ fact2654 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic8 _ _ _ fact2668 fact2670 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic105 _ _ fact2641 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic43 _ _ _ fact2644 fact2685
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(CompactSpace (sp3)) :=
  propLogic32 _ _ fact2642 («conditional_rule.uniform-cone-compact-reflection» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(CompactSpace (sp1)) :=
  propLogic44 _ _ _ fact2644 fact2687 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ParacompactSpace (sp3) :=
  propLogic14 _ _ fact2643 («conditional_rule.uniform-cone-paracompact» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ParacompactSpace (sp1) :=
  propLogic45 _ _ _ fact2644 fact2689 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(T0Space (sp3)) :=
  propLogic107 _ _ fact2616 («conditional_rule.uniform-cone-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(T1Space (sp3)) :=
  propLogic107 _ _ fact2617 («conditional_rule.uniform-cone-t1» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(T2Space (sp3)) :=
  propLogic32 _ _ fact2618 («conditional_rule.uniform-cone-t2-reflection» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(T25Space (sp3)) :=
  propLogic107 _ _ fact2619 («conditional_rule.uniform-cone-urysohn» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic107 _ _ fact2620 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic0 _ _ fact2669 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h6040 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact2698 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  have _h6045 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic1 _ _ fact2692 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic1 _ _ fact2692 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic1 _ _ fact2693 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(ZeroDimensionalSpace (sp3)) :=
  have _h6054 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  have _h6057 : Nonempty (sp21) := condition295
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic32 _ _ fact2639 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(DiscreteTopology (sp3)) :=
  propLogic0 _ _ fact2706 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic32 _ _ fact2640 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(T0Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(T1Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(T2Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact712 («conditional_rule.sum-t2» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(T25Space (sp65)) :=
  propLogic68 _ _ _ Shared03.fact716 («conditional_rule.sum-urysohn» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact692 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : RegularSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact705 Shared00.fact266 («conditional_rule.sum-regular» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : CompletelyRegularSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact682 Shared00.fact243 («conditional_rule.sum-completely-regular»
    (X := (ℕ × WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : NormalSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact697 Shared00.fact260 («conditional_rule.sum-normal» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(PreconnectedSpace (sp65)) :=
  have _h6086 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h6087 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h6090 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h6091 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact2720 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : LocallyConnectedSpace (sp65) :=
  propLogic137 _ _ _ fact332 Shared02.fact392 («conditional_rule.sum-locally-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : LocallyPathConnectedSpace (ℕ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ Shared02.fact266 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (ℕ)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : LocallyPathConnectedSpace (sp65) :=
  propLogic137 _ _ _ fact2723 Shared02.fact391 («conditional_rule.sum-locally-path-connected» (X :=
    (ℕ × WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact693 («conditional_rule.sum-locally-arc-connected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact2719 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic8 _ _ _ fact2722 fact2720 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h6108 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  have _h6109 : Nonempty TopologyByExample.ContinuumCube := condition411
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ × WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic93 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(DiscreteTopology (sp65)) :=
  propLogic93 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X := (ℕ × WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic93 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X := (ℕ ×
    WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact690 Shared00.fact248
    («conditional_rule.sum-countably-metacompact» (X := (ℕ × WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ¬(CompactSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact673 («conditional_rule.sum-compact» (X := (ℕ × WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ParacompactSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact700 Shared00.fact264 («conditional_rule.sum-paracompact» (X := (ℕ
    × WithTopology Bool ⊤)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(T0Space (sp60)) :=
  propLogic97 _ _ _ Shared03.fact710 («conditional_rule.sum-t0» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(T1Space (sp60)) :=
  propLogic97 _ _ _ Shared03.fact711 («conditional_rule.sum-t1» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(T2Space (sp60)) :=
  propLogic97 _ _ _ Shared03.fact712 («conditional_rule.sum-t2» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(T25Space (sp60)) :=
  propLogic97 _ _ _ Shared03.fact716 («conditional_rule.sum-urysohn» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact692 («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : RegularSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact311 Shared03.fact705 («conditional_rule.sum-regular» (X :=
    (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : CompletelyRegularSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact294 Shared03.fact682 («conditional_rule.sum-completely-regular»
    (X := (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : NormalSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact308 Shared03.fact697 («conditional_rule.sum-normal» (X :=
    (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : CompletelyNormalSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact292 Shared03.fact677 («conditional_rule.sum-completely-normal» (X
    := (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

private theorem condition2750 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := by
  have h6154 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := (by
    let X := WithDiscreteTopology ℝ
    exact (inferInstance))
  exact h6154

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(PreconnectedSpace (sp60)) :=
  have _h6155 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2750
  have _h6156 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint (WithDiscreteTopology ℝ))) (Y
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h6159 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2750
  have _h6160 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint (WithDiscreteTopology
    ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact2752 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic0 _ _ fact2751 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact2757 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h6175 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2750
  have _h6176 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact714 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact713 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact715 («conditional_rule.sum-totally-separated» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ZeroDimensionalSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact293 Shared03.fact717 («conditional_rule.sum-zero-dimensional» (X
    := (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact706 («conditional_rule.sum-scattered» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(DiscreteTopology (sp60)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact297 Shared03.fact690
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint (WithDiscreteTopology ℝ))) (Y :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ¬(CompactSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact673 («conditional_rule.sum-compact» (X := (OnePoint
    (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : ParacompactSpace (sp60) :=
  propLogic138 _ _ _ Shared00.fact309 Shared03.fact700 («conditional_rule.sum-paracompact» (X :=
    (OnePoint (WithDiscreteTopology ℝ))) (Y := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : ¬(T0Space (sp75)) :=
  propLogic13 _ _ Shared03.fact710 («conditional_rule.countable-power-t0» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(T1Space (sp75)) :=
  propLogic13 _ _ Shared03.fact711 («conditional_rule.countable-power-t1» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ¬(T2Space (sp75)) :=
  propLogic13 _ _ Shared03.fact712 («conditional_rule.countable-power-t2» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : ¬(T25Space (sp75)) :=
  propLogic13 _ _ Shared03.fact716 («conditional_rule.countable-power-urysohn» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact692 («conditional_rule.countable-power-functionally-hausdorff» (X :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : RegularSpace (sp75) :=
  propLogic14 _ _ Shared03.fact705 («conditional_rule.countable-power-regular» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : CompletelyRegularSpace (sp75) :=
  propLogic14 _ _ Shared03.fact682 («conditional_rule.countable-power-completely-regular» (X := (ℕ
    × WithTopology Bool ⊤)))

private theorem fact2778 : TopologyByExample.EmbeddableInRealLine ℕ :=
    TopologyByExample.PolishSpaces.nat_embeddableInRealLine

private theorem fact2779 : SecondCountableTopology ℕ :=
  propLogic4 _ _ fact2778 (fun _ ↦
    «conditional_rule.embeddable-in-real-line-implies-second-countable» (X := (ℕ)))

private theorem fact2780 : SecondCountableTopology (ℕ × WithTopology Bool ⊤) :=
  propLogic36 _ _ _ fact2779 Shared03.fact825 (fun _ _ ↦
    «conditional_rule.product-second-countable» (X := (ℕ)) (Y := (WithTopology Bool ⊤)))

private theorem fact2781 : SecondCountableTopology (sp75) :=
  propLogic14 _ _ fact2780 («conditional_rule.countable-power-second-countable» (X := (ℕ ×
    WithTopology Bool ⊤)))

private theorem fact2782 : LindelofSpace (sp75) :=
  propLogic3 _ _ fact2781 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : NormalSpace (sp75) :=
  propLogic42 _ _ _ fact2776 fact2782 (fun _ _ ↦ «conditional_rule.regular-lindelof-implies-normal»
    (X := (sp75)))

private theorem fact2784 : HereditarilyLindelofSpace (sp75) :=
  propLogic3 _ _ fact2781 (fun _ ↦
    «conditional_rule.second-countable-implies-hereditarily-lindelof» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : PerfectlyNormalSpace (sp75) :=
  propLogic42 _ _ _ fact2776 fact2784 (fun _ _ ↦
    «conditional_rule.regular-hereditarily-lindelof-implies-perfectly-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : CompletelyNormalSpace (sp75) :=
  propLogic3 _ _ fact2785 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : ¬(PreconnectedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact685 («conditional_rule.countable-power-connected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact702 («conditional_rule.countable-power-path-connected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact2788 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(LocallyConnectedSpace (sp75)) :=
  propLogic20 _ _ _ Shared03.fact685 («conditional_rule.countable-power-locally-connected» (X := (ℕ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(LocallyPathConnectedSpace (sp75)) :=
  propLogic19 _ _ _ Shared03.fact702 («conditional_rule.countable-power-locally-path-connected» (X
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact2791 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact2787 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

private theorem fact2794 : ¬(TopologyByExample.HasCountableDispersionSet (sp75)) :=
  propLogic239 _ _ _ Shared03.fact713 («conditional_rule.countable-power-not-cds-of-not-td» (X :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ fact2794 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact708 («conditional_rule.countable-power-strongly-connected» (X := (ℕ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact714 («conditional_rule.countable-power-totally-path-disconnected» (X
    := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact713 («conditional_rule.countable-power-totally-disconnected» (X :=
    (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact715 («conditional_rule.countable-power-totally-separated» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ZeroDimensionalSpace (sp75) :=
  propLogic14 _ _ Shared03.fact717 («conditional_rule.countable-power-zero-dimensional» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic16 _ _ Shared03.fact709 («conditional_rule.countable-power-scattered» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ¬(DiscreteTopology (sp75)) :=
  propLogic16 _ _ Shared03.fact709 («conditional_rule.countable-power-discrete» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact694 («conditional_rule.countable-power-metrizable» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact674 («conditional_rule.countable-power-completely-metrizable» (X :=
    (ℕ × WithTopology Bool ⊤)))

private theorem fact2805 : TopologyByExample.SigmaLocallyFiniteBase (sp75) :=
  propLogic4 _ _ fact2781 (fun _ ↦
    «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X := (sp75)))

private theorem fact2806 : TopologyByExample.CountablyParacompactSpace (sp75) :=
  propLogic5 _ _ _ fact2776 fact2805 (fun _ _ ↦
    «conditional_rule.regular-sigma-locally-finite-base-implies-countably-paracompact» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic3 _ _ fact2806 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(CompactSpace (sp75)) :=
  propLogic13 _ _ Shared03.fact673 («conditional_rule.countable-power-compact» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : ParacompactSpace (sp75) :=
  propLogic42 _ _ _ fact2776 fact2782 (fun _ _ ↦
    «conditional_rule.regular-lindelof-implies-paracompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : PerfectlyNormalSpace (ℕ × WithTopology Bool ⊤) :=
  have _h6277 : Nonempty ℕ := condition293
  propLogic81 _ _ _ Shared03.fact669 Shared03.fact675
    («conditional_rule.product-with-discrete-first-factor-perfectly-normal» (X := (ℕ)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(TopologyByExample.ArcConnectedSpace (ℕ × WithTopology Bool ⊤)) :=
  propLogic0 _ _ Shared03.fact702 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected»
    (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : ¬(TopologyByExample.BiconnectedSpace (ℕ × WithTopology Bool ⊤)) :=
  propLogic194 _ _ _ Shared03.fact683 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (ℕ)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : ¬(TopologyByExample.HasDispersionPoint (ℕ × WithTopology Bool ⊤)) :=
  propLogic1 _ _ fact2812 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X := (ℕ
    × WithTopology Bool ⊤)))

private theorem fact2814 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

private theorem fact2815 : ¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  propLogic13 _ _ fact1045 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(T0Space (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2815 («conditional_rule.wedge-t0» (X :=
    (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2817 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6293 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : ¬(T1Space (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2817 («conditional_rule.wedge-t1» (X :=
    (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2819 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6298 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(T2Space (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2819 («conditional_rule.wedge-t2» (X :=
    (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2821 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6303 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(T25Space (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2821 («conditional_rule.wedge-urysohn» (X
    := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2823 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6308 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2814 fact2823
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2825 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6313 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : ¬(RegularSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2825 («conditional_rule.wedge-regular» (X
    := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2827 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6318 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2814 fact2827
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2829 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : NormalSpace (sp2) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1021 fact2829
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2831 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic14 _ _ fact1063 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : CompletelyNormalSpace (sp2) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1015 fact2831
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2833 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6331 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2833
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2835 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : PreconnectedSpace (sp2) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1020 fact2835
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2837 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1019 fact2837
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2840 : LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic14 _ _ fact1074 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : LocallyConnectedSpace (sp2) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1024 fact2840
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2842 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  propLogic13 _ _ fact1076 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2842
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2844 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  propLogic129 _ _ _ fact1078 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2844
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2846 : ¬(LindelofSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic10 _ _ _ fact1099 fact1103 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

private theorem fact2847 : ¬(SecondCountableTopology
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) :=
  propLogic1 _ _ fact2846 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

private theorem fact2848 : ¬(SecondCountableTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  propLogic13 _ _ fact2847 («conditional_rule.open-extension-second-countable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

private theorem fact2849 : ¬(SecondCountableTopology (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2848
    («conditional_rule.wedge-second-countable» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2850 : ¬(Finite (sp2)) :=
  propLogic0 _ _ fact2849 (fun _ ↦ «conditional_rule.finite-implies-second-countable» (X := (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2851 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic196 _ _ _ fact2816 fact2850 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp2)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic8 _ _ _ fact2841 fact2843 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp2)))

private theorem fact2853 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : TopologyByExample.StronglyConnectedSpace (sp2) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1034 fact2853
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2855 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6376 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2855
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2857 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6381 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2857
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2859 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6386 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2859
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2861 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6391 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2861
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2863 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  propLogic13 _ _ fact1091 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2863 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2865 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6400 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ¬(DiscreteTopology (sp2)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2814 fact2865 («conditional_rule.wedge-discrete» (X
    := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2867 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6405 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact2814 fact2867 («conditional_rule.wedge-metrizable»
    (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2869 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) :=
  have _h6410 : Nonempty TopologyByExample.OmegaOneTailBernsteinIndiscrete := condition1070
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact2814 fact2869
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2871 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

private theorem fact2872 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic3 _ _ fact2871 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1025 fact2872
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2874 : CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : CompactSpace (sp2) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1012 fact2874
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2876 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2877 : ParacompactSpace (sp2) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact2814 Shared01.fact1032 fact2876
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))

private theorem fact2878 : ¬(T0Space (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))) :=
  propLogic23 _ _ Shared03.fact710 («conditional_rule.open-extension-t0» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2879 : ¬(T0Space (sp20)) :=
  propLogic23 _ _ fact2878 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2880 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact2879 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2881 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

private theorem fact2882 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))) :=
  have _h6438 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2883 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic28 _ _ fact2882 («conditional_rule.closed-extension-nonconstant-path-not-arc-connected»
    (X := (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2884 : ¬(T2Space (sp20)) :=
  propLogic10 _ _ _ fact2881 fact2883 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2885 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact2884 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

private theorem fact2886 : PreirreducibleSpace (sp20) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2887 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic4 _ _ fact2886 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp20)))

private theorem fact2888 : PreconnectedSpace (TopologyByExample.OpenExtension (ℕ × WithTopology
    Bool ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (ℕ × WithTopology Bool ⊤)))

private theorem fact2889 : ¬(Finite (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))) :=
  propLogic23 _ _ fact624 («conditional_rule.open-extension-finite» (X := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact2890 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (ℕ × WithTopology Bool ⊤))) :=
  propLogic196 _ _ _ fact2878 fact2889 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (TopologyByExample.OpenExtension (ℕ
    × WithTopology Bool ⊤))) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2891 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic223 _ _ _ fact2888 fact2890 («conditional_rule.closed-extension-biconnected-reflection»
    (X := (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

private theorem fact2892 : ¬(Subsingleton (sp20)) :=
  propLogic1 _ _ fact2891 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2893 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic12 _ _ _ fact2887 fact2892 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp20)))

private theorem fact2894 : ¬(TopologicalSpace.NoetherianSpace ℕ) :=
  propLogic1 _ _ Shared03.fact671 (fun _ ↦ «conditional_rule.noetherian-implies-compact» (X := (ℕ)))

private theorem fact2895 : ¬(TopologicalSpace.NoetherianSpace (ℕ × WithTopology Bool ⊤)) :=
  have _h6467 : Nonempty ℕ := condition293
  have _h6468 : Nonempty (WithTopology Bool ⊤) := condition12
  propLogic76 _ _ _ fact2894 («conditional_rule.product-noetherian» (X := (ℕ)) (Y := (WithTopology
    Bool ⊤)))

private theorem fact2896 : ¬(TopologicalSpace.NoetherianSpace (TopologyByExample.OpenExtension (ℕ
    × WithTopology Bool ⊤))) :=
  propLogic23 _ _ fact2895 («conditional_rule.open-extension-noetherian» (X := (ℕ × WithTopology
    Bool ⊤)))

private theorem fact2897 : ¬(TopologicalSpace.NoetherianSpace (sp20)) :=
  propLogic23 _ _ fact2896 («conditional_rule.closed-extension-noetherian» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

private theorem fact2898 : ¬(IndiscreteTopology (sp20)) :=
  propLogic0 _ _ fact2897 (fun _ ↦ «conditional_rule.indiscrete-implies-noetherian» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2899 : ¬(RegularSpace (sp20)) :=
  propLogic9 _ _ _ fact2886 fact2898 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2900 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic2 _ _ _ fact2887 fact2898 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp20)))

private theorem fact2901 : TopologyByExample.UltraconnectedSpace (TopologyByExample.OpenExtension
    (ℕ × WithTopology Bool ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-ultraconnected» (X := (ℕ × WithTopology Bool ⊤)))

private theorem fact2902 : TopologyByExample.UltraconnectedSpace (sp20) :=
  propLogic26 _ _ fact2901 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2903 : NormalSpace (sp20) :=
  propLogic3 _ _ fact2902 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (sp20)))

private theorem fact2904 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))) :=
  propLogic23 _ _ fact614 («conditional_rule.open-extension-hereditarily-connected» (X := (ℕ ×
    WithTopology Bool ⊤)))

private theorem fact2905 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp20)) :=
  propLogic23 _ _ fact2904 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2906 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic2 _ _ _ fact2886 fact2905 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2907 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic1 _ _ fact2906 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2908 : PreconnectedSpace (sp20) :=
  propLogic3 _ _ fact2881 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2909 : LocallyPathConnectedSpace (sp20) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2910 : LocallyConnectedSpace (sp20) :=
  propLogic3 _ _ fact2909 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2911 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic28 _ _ fact2882
    («conditional_rule.closed-extension-nonconstant-path-not-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

private theorem fact2912 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension (ℕ ×
    WithTopology Bool ⊤))) :=
  have _h6500 : Nonempty (ℕ × WithTopology Bool ⊤) := condition294
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (ℕ × WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2913 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic62 _ _ fact2912 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2914 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic1 _ _ fact2880 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2915 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic1 _ _ fact2880 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2916 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact2884 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2917 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic9 _ _ _ fact2908 fact2898 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp20)))

private theorem fact2918 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension (ℕ
    × WithTopology Bool ⊤))) :=
  propLogic23 _ _ Shared03.fact706 («conditional_rule.open-extension-scattered» (X := (ℕ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2919 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic23 _ _ fact2918 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2920 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact2919 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2921 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact2884 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp20)))

private theorem fact2922 : Countable (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤)) :=
  propLogic26 _ _ Shared03.fact667 («conditional_rule.open-extension-countable» (X := (ℕ ×
    WithTopology Bool ⊤)))

private theorem fact2923 : Countable (sp20) :=
  propLogic26 _ _ fact2922 («conditional_rule.closed-extension-countable» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2924 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic8 _ _ _ fact2923 fact2919 (fun _ _ ↦
    «conditional_rule.completely-metrizable-countable-implies-scattered» (X := (sp20)))

private theorem fact2925 : CountablyCompactSpace (TopologyByExample.OpenExtension (ℕ ×
    WithTopology Bool ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-compact» (X := (ℕ × WithTopology Bool
    ⊤)))

private theorem fact2926 : CountablyCompactSpace (sp20) :=
  propLogic26 _ _ fact2925 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

private theorem fact2927 : TopologyByExample.CountablyParacompactSpace (sp20) :=
  propLogic4 _ _ fact2926 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2928 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic3 _ _ fact2927 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp20)))

private theorem fact2929 : CompactSpace (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (ℕ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2930 : CompactSpace (sp20) :=
  propLogic26 _ _ fact2929 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2931 : ParacompactSpace (sp20) :=
  propLogic4 _ _ fact2930 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2932 : T0Space (sp68) :=
  propLogic14 _ _ Shared03.fact1152 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2933 : ¬(T1Space (sp68)) :=
  have _h6542 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2934 : ¬(T2Space (sp68)) :=
  have _h6545 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2935 : ¬(T25Space (sp68)) :=
  have _h6548 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2936 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  have _h6551 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2937 : ¬(RegularSpace (sp68)) :=
  have _h6554 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2938 : ¬(CompletelyRegularSpace (sp68)) :=
  have _h6557 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2939 : NormalSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2940 : CompletelyNormalSpace (sp68) :=
  propLogic14 _ _ Shared03.fact1156 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2941 : ¬(PerfectlyNormalSpace (sp68)) :=
  have _h6564 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2942 : PreconnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2943 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2944 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  have _h6571 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic24 _ _ Shared03.fact1170
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2945 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic13 _ _ Shared01.fact563 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2946 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic13 _ _ Shared01.fact564 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2947 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic129 _ _ _ Shared01.fact561 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2948 : TopologyByExample.HasDispersionPoint (sp68) :=
  propLogic64 _ _ Shared03.fact1168 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2949 : TopologyByExample.BiconnectedSpace (sp68) :=
  propLogic3 _ _ fact2948 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2950 : TopologyByExample.StronglyConnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2951 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  have _h6586 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2952 : ¬(TotallyDisconnectedSpace (sp68)) :=
  have _h6589 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2953 : ¬(TotallySeparatedSpace (sp68)) :=
  have _h6592 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2954 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h6595 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2955 : TopologyByExample.ScatteredSpace (sp68) :=
  propLogic14 _ _ Shared03.fact1151 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2956 : ¬(DiscreteTopology (sp68)) :=
  have _h6600 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2957 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  have _h6603 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2958 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  have _h6606 : Nonempty TopologyByExample.OmegaOne := condition44
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)))

private theorem fact2959 : TopologyByExample.CountablyParacompactSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2960 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic3 _ _ fact2959 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2961 : CompactSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2962 : ParacompactSpace (sp68) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (TopologyByExample.OmegaOne)))
-- 000000000000000000000000000000: sum(mysior-space, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness0 : (¬(T0Space ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(T25Space ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.Mysior)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(NormalSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) := ⟨fact0,
    fact1, fact2, fact3, fact4, fact5, fact6, fact7, fact8, fact9, fact14, fact15, fact16, fact17,
    fact18, fact19, fact20, fact21, fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29,
    fact30, fact31, fact32, fact33⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises0 : Core.studyRow ((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (0 : Nat).testBit i.val) :=
  Core.mk_realises 0 (dec_false fact0) (dec_false fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact14) (dec_false fact15) (dec_false fact16) (dec_false fact17)
    (dec_false fact18) (dec_false fact19) (dec_false fact20) (dec_false fact21) (dec_false fact22)
    (dec_false fact23) (dec_false fact24) (dec_false fact25) (dec_false fact26) (dec_false fact27)
    (dec_false fact28) (dec_false fact29) (dec_false fact30) (dec_false fact31) (dec_false fact32)
    (dec_false fact33)

/-- Existence of the indicated topological profile. -/
theorem existsRow0 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (0 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)), inferInstance,
    realises0⟩
-- 111110000000000000000000000000: sum(omega-one, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness5 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))) ∧
    (T1Space ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))) ∧ (T2Space
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))) ∧ (T25Space
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)))) := ⟨fact34, fact35, fact36,
    fact37, fact38, fact39, fact40, fact41, fact42, fact43, fact46, fact47, fact48, fact49, fact50,
    fact51, fact52, fact54, fact55, fact53, fact56, fact57, fact58, fact59, fact60, fact61, fact62,
    fact63, fact64, fact65⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises5 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane))
    = (fun i ↦ (31 : Nat).testBit i.val) :=
  Core.mk_realises 31 (dec_true fact34) (dec_true fact35) (dec_true fact36) (dec_true fact37)
    (dec_true fact38) (dec_false fact39) (dec_false fact40) (dec_false fact41) (dec_false fact42)
    (dec_false fact43) (dec_false fact46) (dec_false fact47) (dec_false fact48) (dec_false fact49)
    (dec_false fact50) (dec_false fact51) (dec_false fact52) (dec_false fact54) (dec_false fact55)
    (dec_false fact53) (dec_false fact56) (dec_false fact57) (dec_false fact58) (dec_false fact59)
    (dec_false fact60) (dec_false fact61) (dec_false fact62) (dec_false fact63) (dec_false fact64)
    (dec_false fact65)

/-- Existence of the indicated topological profile. -/
theorem existsRow5 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises5⟩
-- 111101000000000000000000000000: sum(omega-one, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness7 : (T0Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T25Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact66, fact67, fact68, fact69, fact70,
    fact71, fact72, fact73, fact74, fact75, fact77, fact78, fact79, fact80, fact81, fact82, fact83,
    fact85, fact86, fact84, fact87, fact88, fact89, fact90, fact91, fact92, fact93, fact94, fact95,
    fact96⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises7 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (47 : Nat).testBit i.val) :=
  Core.mk_realises 47 (dec_true fact66) (dec_true fact67) (dec_true fact68) (dec_true fact69)
    (dec_false fact70) (dec_true fact71) (dec_false fact72) (dec_false fact73) (dec_false fact74)
    (dec_false fact75) (dec_false fact77) (dec_false fact78) (dec_false fact79) (dec_false fact80)
    (dec_false fact81) (dec_false fact82) (dec_false fact83) (dec_false fact85) (dec_false fact86)
    (dec_false fact84) (dec_false fact87) (dec_false fact88) (dec_false fact89) (dec_false fact90)
    (dec_false fact91) (dec_false fact92) (dec_false fact93) (dec_false fact94) (dec_false fact95)
    (dec_false fact96)

/-- Existence of the indicated topological profile. -/
theorem existsRow7 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (47 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises7⟩
-- 000000010000000000000000000000: sum(integer-broom, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness11 : (¬(T0Space ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) := ⟨fact97, fact98, fact99, fact100, fact101, fact102, fact103, fact104, fact105,
    fact106, fact108, fact109, fact110, fact111, fact112, fact113, fact114, fact115, fact116,
    fact117, fact118, fact119, fact120, fact121, fact122, fact123, fact124, fact125, fact126,
    fact127⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises11 : Core.studyRow ((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (128 : Nat).testBit i.val) :=
  Core.mk_realises 128 (dec_false fact97) (dec_false fact98) (dec_false fact99) (dec_false fact100)
    (dec_false fact101) (dec_false fact102) (dec_false fact103) (dec_true fact104) (dec_false
    fact105) (dec_false fact106) (dec_false fact108) (dec_false fact109) (dec_false fact110)
    (dec_false fact111) (dec_false fact112) (dec_false fact113) (dec_false fact114) (dec_false
    fact115) (dec_false fact116) (dec_false fact117) (dec_false fact118) (dec_false fact119)
    (dec_false fact120) (dec_false fact121) (dec_false fact122) (dec_false fact123) (dec_false
    fact124) (dec_false fact125) (dec_false fact126) (dec_false fact127)

/-- Existence of the indicated topological profile. -/
theorem existsRow11 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (128 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises11⟩
-- 000000011000000000000000000000: sum(nested-interval, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness15 : (¬(T0Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(T1Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(RegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (NormalSpace ((Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))) ∧
    (¬(PerfectlyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TotallySeparatedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(ZeroDimensionalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) := ⟨fact128, fact129, fact130, fact131,
    fact132, fact133, fact134, fact135, fact136, fact137, fact138, fact139, fact140, fact141,
    fact142, fact143, fact144, fact145, fact146, fact147, fact148, fact149, fact150, fact151,
    fact152, fact153, fact154, fact155, fact156, fact157⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises15 : Core.studyRow ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)) = (fun i ↦ (384 : Nat).testBit i.val) :=
  Core.mk_realises 384 (dec_false fact128) (dec_false fact129) (dec_false fact130) (dec_false
    fact131) (dec_false fact132) (dec_false fact133) (dec_false fact134) (dec_true fact135)
    (dec_true fact136) (dec_false fact137) (dec_false fact138) (dec_false fact139) (dec_false
    fact140) (dec_false fact141) (dec_false fact142) (dec_false fact143) (dec_false fact144)
    (dec_false fact145) (dec_false fact146) (dec_false fact147) (dec_false fact148) (dec_false
    fact149) (dec_false fact150) (dec_false fact151) (dec_false fact152) (dec_false fact153)
    (dec_false fact154) (dec_false fact155) (dec_false fact156) (dec_false fact157)

/-- Existence of the indicated topological profile. -/
theorem existsRow15 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (384 :
    Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)), inferInstance,
    realises15⟩
-- 000000000000010000000000000000: sum(kirch-space, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness68 : (¬(T0Space ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T25Space ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) := ⟨fact158, fact159, fact160, fact161, fact162, fact163, fact164, fact165, fact166,
    fact167, fact169, fact170, fact171, fact172, fact173, fact174, fact175, fact176, fact177,
    fact178, fact179, fact180, fact181, fact182, fact183, fact184, fact185, fact186, fact187,
    fact188⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises68 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (8192 : Nat).testBit i.val) :=
  Core.mk_realises 8192 (dec_false fact158) (dec_false fact159) (dec_false fact160) (dec_false
    fact161) (dec_false fact162) (dec_false fact163) (dec_false fact164) (dec_false fact165)
    (dec_false fact166) (dec_false fact167) (dec_false fact169) (dec_false fact170) (dec_false
    fact171) (dec_true fact172) (dec_false fact173) (dec_false fact174) (dec_false fact175)
    (dec_false fact176) (dec_false fact177) (dec_false fact178) (dec_false fact179) (dec_false
    fact180) (dec_false fact181) (dec_false fact182) (dec_false fact183) (dec_false fact184)
    (dec_false fact185) (dec_false fact186) (dec_false fact187) (dec_false fact188)

/-- Existence of the indicated topological profile. -/
theorem existsRow68 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8192 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises68⟩
-- 100000010000010000000000000000: sum(right-order-reals, omega-one-tail-kirch)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness80 : (T0Space ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch))) ∧
    (¬(T1Space ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T2Space
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T25Space
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (NormalSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(CompletelyNormalSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(PerfectlyNormalSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(PreconnectedSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (LocallyConnectedSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(LocallyPathConnectedSpace ((Topology.WithUpper ℝ)
    ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch))))
    ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(ZeroDimensionalSpace ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(DiscreteTopology ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(CompactSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(ParacompactSpace
    ((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)))) := ⟨fact190, fact196,
    fact200, fact202, fact207, fact211, fact213, fact215, fact217, fact219, fact221, fact222,
    fact223, fact225, fact227, fact229, fact230, fact231, fact232, fact234, fact238, fact240,
    fact242, fact243, fact244, fact246, fact248, fact249, fact250, fact253⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises80 : Core.studyRow ((Topology.WithUpper ℝ) ⊕
    (TopologyByExample.OmegaOneTailKirch)) = (fun i ↦ (8321 : Nat).testBit i.val) :=
  Core.mk_realises 8321 (dec_true fact190) (dec_false fact196) (dec_false fact200) (dec_false
    fact202) (dec_false fact207) (dec_false fact211) (dec_false fact213) (dec_true fact215)
    (dec_false fact217) (dec_false fact219) (dec_false fact221) (dec_false fact222) (dec_false
    fact223) (dec_true fact225) (dec_false fact227) (dec_false fact229) (dec_false fact230)
    (dec_false fact231) (dec_false fact232) (dec_false fact234) (dec_false fact238) (dec_false
    fact240) (dec_false fact242) (dec_false fact243) (dec_false fact244) (dec_false fact246)
    (dec_false fact248) (dec_false fact249) (dec_false fact250) (dec_false fact253)

/-- Existence of the indicated topological profile. -/
theorem existsRow80 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8321 :
    Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℝ) ⊕ (TopologyByExample.OmegaOneTailKirch)), inferInstance, realises80⟩
-- 000000011000010000000000000000: sum(long-circle, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness83 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (NormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) := ⟨fact254, fact255, fact256, fact257, fact258, fact259, fact260,
    fact261, fact262, fact263, fact265, fact266, fact267, fact268, fact269, fact270, fact271,
    fact272, fact273, fact274, fact275, fact276, fact277, fact278, fact279, fact280, fact281,
    fact282, fact283, fact284⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises83 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) = (fun i ↦ (8576 : Nat).testBit i.val) :=
  Core.mk_realises 8576 (dec_false fact254) (dec_false fact255) (dec_false fact256) (dec_false
    fact257) (dec_false fact258) (dec_false fact259) (dec_false fact260) (dec_true fact261)
    (dec_true fact262) (dec_false fact263) (dec_false fact265) (dec_false fact266) (dec_false
    fact267) (dec_true fact268) (dec_false fact269) (dec_false fact270) (dec_false fact271)
    (dec_false fact272) (dec_false fact273) (dec_false fact274) (dec_false fact275) (dec_false
    fact276) (dec_false fact277) (dec_false fact278) (dec_false fact279) (dec_false fact280)
    (dec_false fact281) (dec_false fact282) (dec_false fact283) (dec_false fact284)

/-- Existence of the indicated topological profile. -/
theorem existsRow83 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8576 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises83⟩
-- 000000010011010000000000000000: wedge( rudin-arc-space, indiscrete-loop-blowup( open-extension(
--   sum( open-extension( kirch-space), odd-even))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness111 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))))) := ⟨fact288, fact290,
    fact299, fact301, fact303, fact304, fact307, fact310, fact314, fact317, fact320, fact323,
    fact331, fact336, fact340, fact342, fact346, fact347, fact349, fact351, fact353, fact355,
    fact357, fact359, fact361, fact363, fact365, fact366, fact367, fact368⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises111 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) = (fun i ↦ (11392 :
    Nat).testBit i.val) :=
  Core.mk_realises 11392 (dec_false fact288) (dec_false fact290) (dec_false fact299) (dec_false
    fact301) (dec_false fact303) (dec_false fact304) (dec_false fact307) (dec_true fact310)
    (dec_false fact314) (dec_false fact317) (dec_true fact320) (dec_true fact323) (dec_false
    fact331) (dec_true fact336) (dec_false fact340) (dec_false fact342) (dec_false fact346)
    (dec_false fact347) (dec_false fact349) (dec_false fact351) (dec_false fact353) (dec_false
    fact355) (dec_false fact357) (dec_false fact359) (dec_false fact361) (dec_false fact363)
    (dec_false fact365) (dec_false fact366) (dec_false fact367) (dec_false fact368)

/-- Existence of the indicated topological profile. -/
theorem existsRow111 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11392
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))), inferInstance, realises111⟩
-- 000000000011110000000000000000: product(nested-interval, uniform-cone(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness117 : (¬(T0Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(CompletelyRegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(PerfectlyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.ArcConnectedSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (LocallyConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompactSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) × (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) :=
    ⟨fact370, fact371, fact372, fact373, fact374, fact375, fact376, fact377, fact378, fact379,
    fact380, fact381, fact383, fact384, fact385, fact386, fact387, fact388, fact389, fact390,
    fact391, fact392, fact393, fact394, fact395, fact396, fact397, fact398, fact399, fact400⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises117 : Core.studyRow ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ×
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) = (fun i ↦ (15360 :
    Nat).testBit i.val) :=
  Core.mk_realises 15360 (dec_false fact370) (dec_false fact371) (dec_false fact372) (dec_false
    fact373) (dec_false fact374) (dec_false fact375) (dec_false fact376) (dec_false fact377)
    (dec_false fact378) (dec_false fact379) (dec_true fact380) (dec_true fact381) (dec_true
    fact383) (dec_true fact384) (dec_false fact385) (dec_false fact386) (dec_false fact387)
    (dec_false fact388) (dec_false fact389) (dec_false fact390) (dec_false fact391) (dec_false
    fact392) (dec_false fact393) (dec_false fact394) (dec_false fact395) (dec_false fact396)
    (dec_false fact397) (dec_false fact398) (dec_false fact399) (dec_false fact400)

/-- Existence of the indicated topological profile. -/
theorem existsRow117 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15360
    : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) × (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))), inferInstance, realises117⟩
-- 000000010000011000000000000000: sum(continuum-cube, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness141 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) := ⟨fact401, fact402, fact403, fact404, fact405, fact406, fact407, fact408, fact409,
    fact410, fact412, fact413, fact414, fact415, fact416, fact417, fact418, fact419, fact420,
    fact421, fact422, fact423, fact424, fact425, fact426, fact427, fact428, fact429, fact430,
    fact431⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises141 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (24704 : Nat).testBit i.val) :=
  Core.mk_realises 24704 (dec_false fact401) (dec_false fact402) (dec_false fact403) (dec_false
    fact404) (dec_false fact405) (dec_false fact406) (dec_false fact407) (dec_true fact408)
    (dec_false fact409) (dec_false fact410) (dec_false fact412) (dec_false fact413) (dec_false
    fact414) (dec_true fact415) (dec_true fact416) (dec_false fact417) (dec_false fact418)
    (dec_false fact419) (dec_false fact420) (dec_false fact421) (dec_false fact422) (dec_false
    fact423) (dec_false fact424) (dec_false fact425) (dec_false fact426) (dec_false fact427)
    (dec_false fact428) (dec_false fact429) (dec_false fact430) (dec_false fact431)

/-- Existence of the indicated topological profile. -/
theorem existsRow141 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24704
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises141⟩
-- 000000011000011000000000000000: sum(nested-interval, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness144 : (¬(T0Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T1Space ((Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(T25Space ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(RegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (NormalSpace ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (LocallyConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(TotallySeparatedSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) := ⟨fact432, fact433, fact434, fact435, fact436, fact437, fact438,
    fact439, fact440, fact441, fact442, fact443, fact444, fact445, fact446, fact447, fact448,
    fact449, fact450, fact451, fact452, fact453, fact454, fact455, fact456, fact457, fact458,
    fact459, fact460, fact461⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises144 : Core.studyRow ((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) = (fun i ↦ (24960 : Nat).testBit i.val) :=
  Core.mk_realises 24960 (dec_false fact432) (dec_false fact433) (dec_false fact434) (dec_false
    fact435) (dec_false fact436) (dec_false fact437) (dec_false fact438) (dec_true fact439)
    (dec_true fact440) (dec_false fact441) (dec_false fact442) (dec_false fact443) (dec_false
    fact444) (dec_true fact445) (dec_true fact446) (dec_false fact447) (dec_false fact448)
    (dec_false fact449) (dec_false fact450) (dec_false fact451) (dec_false fact452) (dec_false
    fact453) (dec_false fact454) (dec_false fact455) (dec_false fact456) (dec_false fact457)
    (dec_false fact458) (dec_false fact459) (dec_false fact460) (dec_false fact461)

/-- Existence of the indicated topological profile. -/
theorem existsRow144 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24960
    : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)), inferInstance, realises144⟩
-- 000000000011000000100000000000: product(integer-broom, product(khalimsky-line, nested-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness220 : (¬(T0Space ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(T1Space ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(T25Space ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(RegularSpace ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(NormalSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.IntegerBroom)
    × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(CompactSpace ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))))) := ⟨fact465, fact466, fact467, fact468, fact469, fact470,
    fact471, fact473, fact474, fact475, fact477, fact479, fact484, fact485, fact486, fact487,
    fact490, fact491, fact493, fact494, fact495, fact496, fact497, fact498, fact482, fact499,
    fact500, fact502, fact504, fact506⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises220 : Core.studyRow ((TopologyByExample.IntegerBroom) ×
    ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) = (fun i
    ↦ (265216 : Nat).testBit i.val) :=
  Core.mk_realises 265216 (dec_false fact465) (dec_false fact466) (dec_false fact467) (dec_false
    fact468) (dec_false fact469) (dec_false fact470) (dec_false fact471) (dec_false fact473)
    (dec_false fact474) (dec_false fact475) (dec_true fact477) (dec_true fact479) (dec_false
    fact484) (dec_false fact485) (dec_false fact486) (dec_false fact487) (dec_false fact490)
    (dec_false fact491) (dec_true fact493) (dec_false fact494) (dec_false fact495) (dec_false
    fact496) (dec_false fact497) (dec_false fact498) (dec_false fact482) (dec_false fact499)
    (dec_false fact500) (dec_false fact502) (dec_false fact504) (dec_false fact506)

/-- Existence of the indicated topological profile. -/
theorem existsRow220 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265216
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × ((TopologyByExample.KhalimskyLine) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤))), inferInstance, realises220⟩
-- 000000010011000000100000000000: product(integer-broom, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness224 : (¬(T0Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) := ⟨fact507, fact508, fact509, fact510, fact511, fact512, fact513, fact515, fact516,
    fact517, fact518, fact519, fact523, fact524, fact525, fact526, fact527, fact528, fact529,
    fact530, fact531, fact532, fact533, fact534, fact521, fact535, fact536, fact537, fact538,
    fact539⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises224 : Core.studyRow ((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (265344 : Nat).testBit i.val) :=
  Core.mk_realises 265344 (dec_false fact507) (dec_false fact508) (dec_false fact509) (dec_false
    fact510) (dec_false fact511) (dec_false fact512) (dec_false fact513) (dec_true fact515)
    (dec_false fact516) (dec_false fact517) (dec_true fact518) (dec_true fact519) (dec_false
    fact523) (dec_false fact524) (dec_false fact525) (dec_false fact526) (dec_false fact527)
    (dec_false fact528) (dec_true fact529) (dec_false fact530) (dec_false fact531) (dec_false
    fact532) (dec_false fact533) (dec_false fact534) (dec_false fact521) (dec_false fact535)
    (dec_false fact536) (dec_false fact537) (dec_false fact538) (dec_false fact539)

/-- Existence of the indicated topological profile. -/
theorem existsRow224 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (265344
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises224⟩
-- 000000000011100000100000000000: product(hewitt-condensed-comb, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness228 : (¬(T0Space ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(RegularSpace ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (PreconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.HewittCondensedComb)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) := ⟨fact541, fact542, fact543, fact544, fact545, fact546, fact547,
    fact548, fact549, fact550, fact551, fact552, fact553, fact554, fact555, fact556, fact557,
    fact558, fact559, fact560, fact561, fact562, fact563, fact564, fact565, fact566, fact567,
    fact568, fact569, fact570⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises228 : Core.studyRow ((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) = (fun i ↦ (269312 : Nat).testBit i.val) :=
  Core.mk_realises 269312 (dec_false fact541) (dec_false fact542) (dec_false fact543) (dec_false
    fact544) (dec_false fact545) (dec_false fact546) (dec_false fact547) (dec_false fact548)
    (dec_false fact549) (dec_false fact550) (dec_true fact551) (dec_true fact552) (dec_true
    fact553) (dec_false fact554) (dec_false fact555) (dec_false fact556) (dec_false fact557)
    (dec_false fact558) (dec_true fact559) (dec_false fact560) (dec_false fact561) (dec_false
    fact562) (dec_false fact563) (dec_false fact564) (dec_false fact565) (dec_false fact566)
    (dec_false fact567) (dec_false fact568) (dec_false fact569) (dec_false fact570)

/-- Existence of the indicated topological profile. -/
theorem existsRow228 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269312
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedComb) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises228⟩
-- 000000000010010000100000000000: product(kirch-space, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness239 : (¬(T0Space ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(T25Space ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) := ⟨fact571, fact572, fact573, fact574, fact575, fact576, fact577, fact578, fact579,
    fact580, fact581, fact582, fact583, fact584, fact585, fact586, fact587, fact588, fact589,
    fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598, fact599,
    fact600⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises239 : Core.studyRow ((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (271360 : Nat).testBit i.val) :=
  Core.mk_realises 271360 (dec_false fact571) (dec_false fact572) (dec_false fact573) (dec_false
    fact574) (dec_false fact575) (dec_false fact576) (dec_false fact577) (dec_false fact578)
    (dec_false fact579) (dec_false fact580) (dec_true fact581) (dec_false fact582) (dec_false
    fact583) (dec_true fact584) (dec_false fact585) (dec_false fact586) (dec_false fact587)
    (dec_false fact588) (dec_true fact589) (dec_false fact590) (dec_false fact591) (dec_false
    fact592) (dec_false fact593) (dec_false fact594) (dec_false fact595) (dec_false fact596)
    (dec_false fact597) (dec_false fact598) (dec_false fact599) (dec_false fact600)

/-- Existence of the indicated topological profile. -/
theorem existsRow239 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271360
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)),
    inferInstance, realises239⟩
-- 000000000011011000100000000000: closed-extension(odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness265 : (¬(T0Space (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology
    Bool ⊤))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)))) := ⟨fact601, fact602, fact603,
    fact604, fact605, fact606, fact607, fact612, fact616, fact617, fact619, fact618, fact620,
    fact622, fact621, fact623, fact626, fact627, fact609, fact628, fact629, fact630, fact631,
    fact632, fact633, fact634, fact636, fact641, fact642, fact644⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises265 : Core.studyRow (TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤))
    = (fun i ↦ (289792 : Nat).testBit i.val) :=
  Core.mk_realises 289792 (dec_false fact601) (dec_false fact602) (dec_false fact603) (dec_false
    fact604) (dec_false fact605) (dec_false fact606) (dec_false fact607) (dec_false fact612)
    (dec_false fact616) (dec_false fact617) (dec_true fact619) (dec_true fact618) (dec_false
    fact620) (dec_true fact622) (dec_true fact621) (dec_false fact623) (dec_false fact626)
    (dec_false fact627) (dec_true fact609) (dec_false fact628) (dec_false fact629) (dec_false
    fact630) (dec_false fact631) (dec_false fact632) (dec_false fact633) (dec_false fact634)
    (dec_false fact636) (dec_false fact641) (dec_false fact642) (dec_false fact644)

/-- Existence of the indicated topological profile. -/
theorem existsRow265 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289792
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (ℕ × WithTopology Bool ⊤)), inferInstance, realises265⟩
-- 000000011011111100100000000000: product(indiscrete-reals, nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness293 : (¬(T0Space ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(T2Space ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(RegularSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (NormalSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology (ℝ) ⊤) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (LocallyConnectedSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    ∧ (LocallyPathConnectedSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology (ℝ) ⊤) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace ((WithTopology (ℝ) ⊤) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology (ℝ) ⊤) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((WithTopology (ℝ)
    ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology
    (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology (ℝ) ⊤) ×
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology (ℝ)
    ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((WithTopology (ℝ) ⊤)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace ((WithTopology (ℝ) ⊤)
    × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) := ⟨fact646, fact647, fact648, fact649,
    fact650, fact651, fact652, fact653, fact654, fact655, fact656, fact657, fact658, fact659,
    fact660, fact661, fact662, fact663, fact664, fact665, fact666, fact667, fact668, fact669,
    fact670, fact671, fact672, fact673, fact674, fact675⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises293 : Core.studyRow ((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤)) = (fun i ↦ (327040 : Nat).testBit i.val) :=
  Core.mk_realises 327040 (dec_false fact646) (dec_false fact647) (dec_false fact648) (dec_false
    fact649) (dec_false fact650) (dec_false fact651) (dec_false fact652) (dec_true fact653)
    (dec_true fact654) (dec_false fact655) (dec_true fact656) (dec_true fact657) (dec_true fact658)
    (dec_true fact659) (dec_true fact660) (dec_true fact661) (dec_false fact662) (dec_false
    fact663) (dec_true fact664) (dec_false fact665) (dec_false fact666) (dec_false fact667)
    (dec_false fact668) (dec_false fact669) (dec_false fact670) (dec_false fact671) (dec_false
    fact672) (dec_false fact673) (dec_false fact674) (dec_false fact675)

/-- Existence of the indicated topological profile. -/
theorem existsRow293 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (327040
    : Nat).testBit i.val) :=
  ⟨((WithTopology (ℝ) ⊤) × (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)), inferInstance,
    realises293⟩
-- 100000010000010000000001000000: sum( omega-one-tail-khalimsky-omega-one,
--   right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness394 : (T0Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne)
    ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact676, fact677, fact678, fact679, fact680, fact681, fact682,
    fact684, fact685, fact686, fact688, fact689, fact690, fact691, fact692, fact694, fact695,
    fact696, fact697, fact698, fact699, fact700, fact701, fact702, fact703, fact704, fact705,
    fact706, fact707, fact708⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises394 : Core.studyRow ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (Topology.WithUpper ℕᵒᵈ)) = (fun i ↦ (8396929 : Nat).testBit i.val) :=
  Core.mk_realises 8396929 (dec_true fact676) (dec_false fact677) (dec_false fact678) (dec_false
    fact679) (dec_false fact680) (dec_false fact681) (dec_false fact682) (dec_true fact684)
    (dec_false fact685) (dec_false fact686) (dec_false fact688) (dec_false fact689) (dec_false
    fact690) (dec_true fact691) (dec_false fact692) (dec_false fact694) (dec_false fact695)
    (dec_false fact696) (dec_false fact697) (dec_false fact698) (dec_false fact699) (dec_false
    fact700) (dec_false fact701) (dec_true fact702) (dec_false fact703) (dec_false fact704)
    (dec_false fact705) (dec_false fact706) (dec_false fact707) (dec_false fact708)

/-- Existence of the indicated topological profile. -/
theorem existsRow394 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8396929 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕ (Topology.WithUpper ℕᵒᵈ)), inferInstance,
    realises394⟩
-- 100000010011010000100001000000: product( omega-one-tail-khalimsky-omega-one,
--   right-order-reverse-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness404 : (T0Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper
    ℕᵒᵈ))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper
    ℕᵒᵈ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)))) := ⟨fact709, fact710, fact711, fact712, fact713, fact714, fact715,
    fact717, fact718, fact719, fact720, fact721, fact725, fact726, fact727, fact728, fact729,
    fact730, fact731, fact732, fact733, fact734, fact735, fact722, fact723, fact736, fact737,
    fact738, fact739, fact740⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises404 : Core.studyRow ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (Topology.WithUpper ℕᵒᵈ)) = (fun i ↦ (8662145 : Nat).testBit i.val) :=
  Core.mk_realises 8662145 (dec_true fact709) (dec_false fact710) (dec_false fact711) (dec_false
    fact712) (dec_false fact713) (dec_false fact714) (dec_false fact715) (dec_true fact717)
    (dec_false fact718) (dec_false fact719) (dec_true fact720) (dec_true fact721) (dec_false
    fact725) (dec_true fact726) (dec_false fact727) (dec_false fact728) (dec_false fact729)
    (dec_false fact730) (dec_true fact731) (dec_false fact732) (dec_false fact733) (dec_false
    fact734) (dec_false fact735) (dec_true fact722) (dec_false fact723) (dec_false fact736)
    (dec_false fact737) (dec_false fact738) (dec_false fact739) (dec_false fact740)

/-- Existence of the indicated topological profile. -/
theorem existsRow404 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8662145 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (Topology.WithUpper ℕᵒᵈ)), inferInstance,
    realises404⟩
-- 111111110000000000000000000100: sum(omega-one, continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness439 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))
    ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube))) ∧ (T2Space
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube))) ∧ (T25Space
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (RegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)))) := ⟨fact741, fact742,
    fact743, fact744, fact745, fact746, fact747, fact748, fact749, fact750, fact751, fact752,
    fact753, fact754, fact755, fact756, fact757, fact759, fact760, fact758, fact761, fact762,
    fact763, fact764, fact765, fact766, fact767, fact768, fact769, fact770⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises439 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (134217983 : Nat).testBit i.val) :=
  Core.mk_realises 134217983 (dec_true fact741) (dec_true fact742) (dec_true fact743) (dec_true
    fact744) (dec_true fact745) (dec_true fact746) (dec_true fact747) (dec_true fact748) (dec_false
    fact749) (dec_false fact750) (dec_false fact751) (dec_false fact752) (dec_false fact753)
    (dec_false fact754) (dec_false fact755) (dec_false fact756) (dec_false fact757) (dec_false
    fact759) (dec_false fact760) (dec_false fact758) (dec_false fact761) (dec_false fact762)
    (dec_false fact763) (dec_false fact764) (dec_false fact765) (dec_false fact766) (dec_false
    fact767) (dec_true fact768) (dec_false fact769) (dec_false fact770)

/-- Existence of the indicated topological profile. -/
theorem existsRow439 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217983 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.ContinuumCube)), inferInstance, realises439⟩
-- 100000011000000000000000000100: sum(omega-one-tail-comb, omega-one-tail-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness441 : (T0Space ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompactSpace ((TopologyByExample.OmegaOneTailComb)
    ⊕ (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)))) := ⟨fact772,
    fact778, fact780, fact782, fact787, fact791, fact793, fact796, fact797, fact799, fact800,
    fact801, fact802, fact804, fact806, fact808, fact809, fact810, fact811, fact814, fact816,
    fact818, fact820, fact823, fact825, fact829, fact831, fact834, fact835, fact836⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises441 : Core.studyRow ((TopologyByExample.OmegaOneTailComb) ⊕
    (TopologyByExample.OmegaOneTailComb)) = (fun i ↦ (134218113 : Nat).testBit i.val) :=
  Core.mk_realises 134218113 (dec_true fact772) (dec_false fact778) (dec_false fact780) (dec_false
    fact782) (dec_false fact787) (dec_false fact791) (dec_false fact793) (dec_true fact796)
    (dec_true fact797) (dec_false fact799) (dec_false fact800) (dec_false fact801) (dec_false
    fact802) (dec_false fact804) (dec_false fact806) (dec_false fact808) (dec_false fact809)
    (dec_false fact810) (dec_false fact811) (dec_false fact814) (dec_false fact816) (dec_false
    fact818) (dec_false fact820) (dec_false fact823) (dec_false fact825) (dec_false fact829)
    (dec_false fact831) (dec_true fact834) (dec_false fact835) (dec_false fact836)

/-- Existence of the indicated topological profile. -/
theorem existsRow441 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218113 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailComb) ⊕ (TopologyByExample.OmegaOneTailComb)), inferInstance,
    realises441⟩
-- 000001111000000000000000000100: indiscrete-loop-blowup(omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness442 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))
    ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))))
    ∧ (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)))) := ⟨fact838, fact839,
    fact840, fact841, fact842, fact843, fact844, fact845, fact846, fact847, fact848, fact851,
    fact852, fact853, fact854, fact855, fact856, fact857, fact858, fact859, fact860, fact861,
    fact862, fact863, fact864, fact865, fact866, fact867, fact868, fact869⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises442 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OmegaOne)) = (fun i ↦ (134218208 : Nat).testBit i.val) :=
  Core.mk_realises 134218208 (dec_false fact838) (dec_false fact839) (dec_false fact840) (dec_false
    fact841) (dec_false fact842) (dec_true fact843) (dec_true fact844) (dec_true fact845) (dec_true
    fact846) (dec_false fact847) (dec_false fact848) (dec_false fact851) (dec_false fact852)
    (dec_false fact853) (dec_false fact854) (dec_false fact855) (dec_false fact856) (dec_false
    fact857) (dec_false fact858) (dec_false fact859) (dec_false fact860) (dec_false fact861)
    (dec_false fact862) (dec_false fact863) (dec_false fact864) (dec_false fact865) (dec_false
    fact866) (dec_true fact867) (dec_false fact868) (dec_false fact869)

/-- Existence of the indicated topological profile. -/
theorem existsRow442 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218208 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OmegaOne)), inferInstance,
    realises442⟩
-- 111111100010000000000000000100: wedge(knaster-kuratowski-fan, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness456 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)))) := ⟨fact875, fact876, fact877, fact881, fact883, fact884,
    fact885, fact889, fact891, fact894, fact897, fact898, fact899, fact900, fact901, fact902,
    fact909, fact910, fact911, fact908, fact912, fact913, fact914, fact915, fact916, fact918,
    fact919, fact921, fact922, fact924⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises456 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.Niemytzki)) = (fun i ↦ (134218879 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218879 (dec_true fact875) (dec_true fact876) (dec_true fact877) (dec_true
    fact881) (dec_true fact883) (dec_true fact884) (dec_true fact885) (dec_false fact889)
    (dec_false fact891) (dec_false fact894) (dec_true fact897) (dec_false fact898) (dec_false
    fact899) (dec_false fact900) (dec_false fact901) (dec_false fact902) (dec_false fact909)
    (dec_false fact910) (dec_false fact911) (dec_false fact908) (dec_false fact912) (dec_false
    fact913) (dec_false fact914) (dec_false fact915) (dec_false fact916) (dec_false fact918)
    (dec_false fact919) (dec_true fact921) (dec_false fact922) (dec_false fact924)

/-- Existence of the indicated topological profile. -/
theorem existsRow456 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218879 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.Niemytzki)), inferInstance, realises456⟩
-- 000001100000010000000000000100: sum(long-circle, indiscrete-loop-blowup(niemytzki-plane))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness509 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(T25Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧ (¬(NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(ParacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) := ⟨fact926, fact928, fact932, fact934, fact936, fact938,
    fact940, fact942, fact944, fact946, fact948, fact949, fact950, fact953, fact954, fact955,
    fact956, fact957, fact958, fact960, fact962, fact964, fact966, fact968, fact971, fact973,
    fact975, fact977, fact980, fact982⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises509 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))) = (fun i ↦ (134226016 :
    Nat).testBit i.val) :=
  Core.mk_realises 134226016 (dec_false fact926) (dec_false fact928) (dec_false fact932) (dec_false
    fact934) (dec_false fact936) (dec_true fact938) (dec_true fact940) (dec_false fact942)
    (dec_false fact944) (dec_false fact946) (dec_false fact948) (dec_false fact949) (dec_false
    fact950) (dec_true fact953) (dec_false fact954) (dec_false fact955) (dec_false fact956)
    (dec_false fact957) (dec_false fact958) (dec_false fact960) (dec_false fact962) (dec_false
    fact964) (dec_false fact966) (dec_false fact968) (dec_false fact971) (dec_false fact973)
    (dec_false fact975) (dec_true fact977) (dec_false fact980) (dec_false fact982)

/-- Existence of the indicated topological profile. -/
theorem existsRow509 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226016 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))), inferInstance, realises509⟩
-- 111111100000010000000000000100: sum(long-circle, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness510 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki))) ∧ (T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(PreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧ (LocallyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(TotallyDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)))) := ⟨fact983, fact984,
    fact985, fact986, fact987, fact988, fact989, fact990, fact991, fact992, fact993, fact994,
    fact995, fact996, fact997, fact998, fact999, fact1001, fact1002, fact1000, fact1003, fact1004,
    fact1005, fact1006, fact1007, fact1008, fact1009, fact1010, fact1011, fact1012⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises510 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.Niemytzki)) = (fun i ↦ (134226047 : Nat).testBit i.val) :=
  Core.mk_realises 134226047 (dec_true fact983) (dec_true fact984) (dec_true fact985) (dec_true
    fact986) (dec_true fact987) (dec_true fact988) (dec_true fact989) (dec_false fact990)
    (dec_false fact991) (dec_false fact992) (dec_false fact993) (dec_false fact994) (dec_false
    fact995) (dec_true fact996) (dec_false fact997) (dec_false fact998) (dec_false fact999)
    (dec_false fact1001) (dec_false fact1002) (dec_false fact1000) (dec_false fact1003) (dec_false
    fact1004) (dec_false fact1005) (dec_false fact1006) (dec_false fact1007) (dec_false fact1008)
    (dec_false fact1009) (dec_true fact1010) (dec_false fact1011) (dec_false fact1012)

/-- Existence of the indicated topological profile. -/
theorem existsRow510 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226047 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.Niemytzki)), inferInstance,
    realises510⟩
-- 100000010000010000000000000100: sum(omega-one-tail-kirch, omega-one-tail-kirch)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness512 : (T0Space ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (NormalSpace ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)))) := ⟨fact1013,
    fact1014, fact1015, fact1016, fact1017, fact1018, fact1019, fact1020, fact1021, fact1022,
    fact1023, fact1024, fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031,
    fact1032, fact1033, fact1034, fact1035, fact1036, fact1037, fact1038, fact1039, fact1042,
    fact1043, fact1044⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises512 : Core.studyRow ((TopologyByExample.OmegaOneTailKirch) ⊕
    (TopologyByExample.OmegaOneTailKirch)) = (fun i ↦ (134226049 : Nat).testBit i.val) :=
  Core.mk_realises 134226049 (dec_true fact1013) (dec_false fact1014) (dec_false fact1015)
    (dec_false fact1016) (dec_false fact1017) (dec_false fact1018) (dec_false fact1019) (dec_true
    fact1020) (dec_false fact1021) (dec_false fact1022) (dec_false fact1023) (dec_false fact1024)
    (dec_false fact1025) (dec_true fact1026) (dec_false fact1027) (dec_false fact1028) (dec_false
    fact1029) (dec_false fact1030) (dec_false fact1031) (dec_false fact1032) (dec_false fact1033)
    (dec_false fact1034) (dec_false fact1035) (dec_false fact1036) (dec_false fact1037) (dec_false
    fact1038) (dec_false fact1039) (dec_true fact1042) (dec_false fact1043) (dec_false fact1044)

/-- Existence of the indicated topological profile. -/
theorem existsRow512 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226049 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKirch) ⊕ (TopologyByExample.OmegaOneTailKirch)), inferInstance,
    realises512⟩
-- 000000011000010000000000000100: sum( omega-one-tail-bernstein-indiscrete,
--   omega-one-tail-bernstein-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness515 : (¬(T0Space ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailBernsteinIndiscrete)
    ⊕ (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) := ⟨fact1046, fact1048, fact1050,
    fact1052, fact1058, fact1060, fact1062, fact1065, fact1066, fact1069, fact1071, fact1072,
    fact1073, fact1075, fact1077, fact1079, fact1080, fact1081, fact1082, fact1084, fact1086,
    fact1088, fact1090, fact1092, fact1095, fact1096, fact1098, fact1102, fact1104, fact1106⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises515 : Core.studyRow ((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)) = (fun i ↦ (134226304 : Nat).testBit
    i.val) :=
  Core.mk_realises 134226304 (dec_false fact1046) (dec_false fact1048) (dec_false fact1050)
    (dec_false fact1052) (dec_false fact1058) (dec_false fact1060) (dec_false fact1062) (dec_true
    fact1065) (dec_true fact1066) (dec_false fact1069) (dec_false fact1071) (dec_false fact1072)
    (dec_false fact1073) (dec_true fact1075) (dec_false fact1077) (dec_false fact1079) (dec_false
    fact1080) (dec_false fact1081) (dec_false fact1082) (dec_false fact1084) (dec_false fact1086)
    (dec_false fact1088) (dec_false fact1090) (dec_false fact1092) (dec_false fact1095) (dec_false
    fact1096) (dec_false fact1098) (dec_true fact1102) (dec_false fact1104) (dec_false fact1106)

/-- Existence of the indicated topological profile. -/
theorem existsRow515 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226304 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailBernsteinIndiscrete) ⊕
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)), inferInstance, realises515⟩
-- 100000011000010000000000000100: sum(omega-one-tail-bernstein, omega-one-tail-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness516 : (T0Space ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein))) ∧
    (CompletelyNormalSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)))) := ⟨fact1108, fact1114, fact1118, fact1120,
    fact1125, fact1129, fact1131, fact1134, fact1135, fact1137, fact1138, fact1139, fact1140,
    fact1142, fact1144, fact1146, fact1147, fact1148, fact1149, fact1151, fact1155, fact1157,
    fact1159, fact1160, fact1161, fact1165, fact1167, fact1170, fact1171, fact1172⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises516 : Core.studyRow ((TopologyByExample.OmegaOneTailBernstein) ⊕
    (TopologyByExample.OmegaOneTailBernstein)) = (fun i ↦ (134226305 : Nat).testBit i.val) :=
  Core.mk_realises 134226305 (dec_true fact1108) (dec_false fact1114) (dec_false fact1118)
    (dec_false fact1120) (dec_false fact1125) (dec_false fact1129) (dec_false fact1131) (dec_true
    fact1134) (dec_true fact1135) (dec_false fact1137) (dec_false fact1138) (dec_false fact1139)
    (dec_false fact1140) (dec_true fact1142) (dec_false fact1144) (dec_false fact1146) (dec_false
    fact1147) (dec_false fact1148) (dec_false fact1149) (dec_false fact1151) (dec_false fact1155)
    (dec_false fact1157) (dec_false fact1159) (dec_false fact1160) (dec_false fact1161) (dec_false
    fact1165) (dec_false fact1167) (dec_true fact1170) (dec_false fact1171) (dec_false fact1172)

/-- Existence of the indicated topological profile. -/
theorem existsRow516 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226305 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailBernstein) ⊕ (TopologyByExample.OmegaOneTailBernstein)),
    inferInstance, realises516⟩
-- 111111100010010000000000000100: wedge(closed-long-ray, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness531 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.Niemytzki))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.Niemytzki)))) := ⟨fact1173, fact1174,
    fact1175, fact1176, fact1177, fact1178, fact1179, fact1180, fact1181, fact1182, fact1183,
    fact1184, fact1185, fact1186, fact1187, fact1188, fact1194, fact1195, fact1196, fact1197,
    fact1198, fact1199, fact1200, fact1201, fact1202, fact1203, fact1204, fact1205, fact1206,
    fact1207⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises531 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.Niemytzki)) = (fun i ↦ (134227071 : Nat).testBit
    i.val) :=
  Core.mk_realises 134227071 (dec_true fact1173) (dec_true fact1174) (dec_true fact1175) (dec_true
    fact1176) (dec_true fact1177) (dec_true fact1178) (dec_true fact1179) (dec_false fact1180)
    (dec_false fact1181) (dec_false fact1182) (dec_true fact1183) (dec_false fact1184) (dec_false
    fact1185) (dec_true fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false fact1194)
    (dec_false fact1195) (dec_false fact1196) (dec_false fact1197) (dec_false fact1198) (dec_false
    fact1199) (dec_false fact1200) (dec_false fact1201) (dec_false fact1202) (dec_false fact1203)
    (dec_false fact1204) (dec_true fact1205) (dec_false fact1206) (dec_false fact1207)

/-- Existence of the indicated topological profile. -/
theorem existsRow531 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227071 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.Niemytzki)), inferInstance, realises531⟩
-- 000000010011010000000000000100: indiscrete-tail-blowup( uniform-cone(
--   omega-one-tail-kirch-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness547 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) := ⟨fact1208, fact1209, fact1212, fact1213,
    fact1214, fact1215, fact1216, fact1217, fact1218, fact1219, fact1220, fact1210, fact1211,
    fact1221, fact1222, fact1223, fact1224, fact1225, fact1226, fact1227, fact1228, fact1229,
    fact1230, fact1231, fact1234, fact1235, fact1236, fact1237, fact1238, fact1239⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises547 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))) = (fun i ↦
    (134229120 : Nat).testBit i.val) :=
  Core.mk_realises 134229120 (dec_false fact1208) (dec_false fact1209) (dec_false fact1212)
    (dec_false fact1213) (dec_false fact1214) (dec_false fact1215) (dec_false fact1216) (dec_true
    fact1217) (dec_false fact1218) (dec_false fact1219) (dec_true fact1220) (dec_true fact1210)
    (dec_false fact1211) (dec_true fact1221) (dec_false fact1222) (dec_false fact1223) (dec_false
    fact1224) (dec_false fact1225) (dec_false fact1226) (dec_false fact1227) (dec_false fact1228)
    (dec_false fact1229) (dec_false fact1230) (dec_false fact1231) (dec_false fact1234) (dec_false
    fact1235) (dec_false fact1236) (dec_true fact1237) (dec_false fact1238) (dec_false fact1239)

/-- Existence of the indicated topological profile. -/
theorem existsRow547 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229120 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))), inferInstance, realises547⟩
-- 100000010011110000000000000100: uniform-cone(omega-one-tail-kirch)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness566 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)))) := ⟨fact1240, fact1241,
    fact1242, fact1243, fact1244, fact1245, fact1246, fact1247, fact1248, fact1249, fact1251,
    fact1250, fact1252, fact1253, fact1254, fact1255, fact1256, fact1257, fact1258, fact1259,
    fact1260, fact1261, fact1262, fact1263, fact1265, fact1264, fact1266, fact1267, fact1268,
    fact1269⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises566 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirch)) = (fun i ↦ (134233217 : Nat).testBit i.val) :=
  Core.mk_realises 134233217 (dec_true fact1240) (dec_false fact1241) (dec_false fact1242)
    (dec_false fact1243) (dec_false fact1244) (dec_false fact1245) (dec_false fact1246) (dec_true
    fact1247) (dec_false fact1248) (dec_false fact1249) (dec_true fact1251) (dec_true fact1250)
    (dec_true fact1252) (dec_true fact1253) (dec_false fact1254) (dec_false fact1255) (dec_false
    fact1256) (dec_false fact1257) (dec_false fact1258) (dec_false fact1259) (dec_false fact1260)
    (dec_false fact1261) (dec_false fact1262) (dec_false fact1263) (dec_false fact1265) (dec_false
    fact1264) (dec_false fact1266) (dec_true fact1267) (dec_false fact1268) (dec_false fact1269)

/-- Existence of the indicated topological profile. -/
theorem existsRow566 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233217 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirch)), inferInstance,
    realises566⟩
-- 000001100000011000000000000100: sum(niemytzki-plane, indiscrete-loop-blowup(niemytzki-plane))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness579 : (¬(T0Space ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(T1Space
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(T2Space ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(T25Space
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (RegularSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧ (¬(NormalSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (LocallyConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompactSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))))) := ⟨fact1270, fact1271, fact1272, fact1273, fact1274,
    fact1275, fact1276, fact1277, fact1278, fact1279, fact1280, fact1281, fact1282, fact1283,
    fact1284, fact1285, fact1286, fact1287, fact1288, fact1289, fact1290, fact1291, fact1292,
    fact1293, fact1294, fact1295, fact1296, fact1297, fact1298, fact1299⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises579 : Core.studyRow ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))) = (fun i ↦ (134242400 :
    Nat).testBit i.val) :=
  Core.mk_realises 134242400 (dec_false fact1270) (dec_false fact1271) (dec_false fact1272)
    (dec_false fact1273) (dec_false fact1274) (dec_true fact1275) (dec_true fact1276) (dec_false
    fact1277) (dec_false fact1278) (dec_false fact1279) (dec_false fact1280) (dec_false fact1281)
    (dec_false fact1282) (dec_true fact1283) (dec_true fact1284) (dec_false fact1285) (dec_false
    fact1286) (dec_false fact1287) (dec_false fact1288) (dec_false fact1289) (dec_false fact1290)
    (dec_false fact1291) (dec_false fact1292) (dec_false fact1293) (dec_false fact1294) (dec_false
    fact1295) (dec_false fact1296) (dec_true fact1297) (dec_false fact1298) (dec_false fact1299)

/-- Existence of the indicated topological profile. -/
theorem existsRow579 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242400 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))), inferInstance, realises579⟩
-- 000000010000011000000000000100: sum( omega-one-tail-hewitt-star-indiscrete-loop,
--   omega-one-tail-hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness580 : (¬(T0Space ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)
    ⊕ (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)))) := ⟨fact1301, fact1303, fact1307,
    fact1309, fact1315, fact1317, fact1319, fact1321, fact1323, fact1325, fact1327, fact1328,
    fact1329, fact1331, fact1332, fact1333, fact1334, fact1335, fact1336, fact1338, fact1340,
    fact1342, fact1344, fact1346, fact1348, fact1350, fact1352, fact1356, fact1358, fact1360⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises580 : Core.studyRow ((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) = (fun i ↦ (134242432 : Nat).testBit
    i.val) :=
  Core.mk_realises 134242432 (dec_false fact1301) (dec_false fact1303) (dec_false fact1307)
    (dec_false fact1309) (dec_false fact1315) (dec_false fact1317) (dec_false fact1319) (dec_true
    fact1321) (dec_false fact1323) (dec_false fact1325) (dec_false fact1327) (dec_false fact1328)
    (dec_false fact1329) (dec_true fact1331) (dec_true fact1332) (dec_false fact1333) (dec_false
    fact1334) (dec_false fact1335) (dec_false fact1336) (dec_false fact1338) (dec_false fact1340)
    (dec_false fact1342) (dec_false fact1344) (dec_false fact1346) (dec_false fact1348) (dec_false
    fact1350) (dec_false fact1352) (dec_true fact1356) (dec_false fact1358) (dec_false fact1360)

/-- Existence of the indicated topological profile. -/
theorem existsRow580 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242432 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ⊕
    (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)), inferInstance, realises580⟩
-- 000000011000011000000000000100: sum( omega-one-tail-indiscrete-pair,
--   omega-one-tail-indiscrete-pair)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10
