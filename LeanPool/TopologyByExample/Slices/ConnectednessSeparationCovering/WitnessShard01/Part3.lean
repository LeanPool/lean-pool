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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.CircleTwoOrigins
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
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
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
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
import LeanPool.TopologyByExample.Theorems.DoubledCircleArcs
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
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
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact328
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : NormalSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact363 Shared00.fact348
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact324
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : PreconnectedSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact351 Shared00.fact332
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact346
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h4531 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared03.fact351 Shared00.fact332
    Shared00.fact344 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact2245 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(DiscreteTopology (sp7)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact158 Shared00.fact336
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : CompactSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact141 Shared00.fact322
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ParacompactSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared00.fact343 Shared00.fact181 Shared00.fact350
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : T0Space (sp31) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact162 Shared02.fact538
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(T1Space (sp31)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(T2Space (sp31)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(T25Space (sp31)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(RegularSpace (sp31)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : NormalSpace (sp31) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact363 Shared02.fact544
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : PreconnectedSpace (sp31) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact351 Shared02.fact530
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  have _h4592 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared03.fact351 Shared02.fact530
    Shared02.fact540 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact2275 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(DiscreteTopology (sp31)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact158 Shared02.fact533
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : CompactSpace (sp31) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact141 Shared02.fact522
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ParacompactSpace (sp31) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared02.fact539 Shared00.fact181 Shared02.fact545
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : T0Space (sp50) :=
  propLogic5 _ _ _ Shared00.fact162 Shared01.fact727 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : T1Space (sp50) :=
  propLogic5 _ _ _ Shared00.fact167 Shared03.fact371 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : T2Space (sp50) :=
  propLogic5 _ _ _ Shared00.fact176 Shared03.fact370 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : T25Space (sp50) :=
  propLogic5 _ _ _ Shared00.fact192 Shared00.fact1066 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : TopologyByExample.FunctionallyHausdorffSpace (sp50) :=
  propLogic5 _ _ _ Shared00.fact163 Shared00.fact1052 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : RegularSpace (sp50) :=
  propLogic5 _ _ _ Shared03.fact366 Shared03.fact377 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : CompletelyRegularSpace (sp50) :=
  propLogic5 _ _ _ Shared03.fact346 Shared03.fact380 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

private theorem fact2296 : TopologyByExample.SigmaLocallyFiniteBase TopologyByExample.WarsawCircle
    :=
  propLogic4 _ _ Shared03.fact369 (fun _ ↦
    «conditional_rule.metrizable-implies-sigma-locally-finite-base» (X :=
    (TopologyByExample.WarsawCircle)))

private theorem fact2297 : SecondCountableTopology TopologyByExample.WarsawCircle :=
  propLogic6 _ _ _ Shared03.fact385 fact2296 (fun _ _ ↦
    «conditional_rule.countably-compact-sigma-locally-finite-base-implies-second-countable» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : NormalSpace (sp50) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact363 Shared00.fact157 Shared03.fact378
    Shared03.fact377 fact2297 («conditional_rule.product-normal-compact-regular-second-countable»
    (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

private theorem fact2299 : FirstCountableTopology TopologyByExample.WarsawCircle :=
  propLogic3 _ _ Shared03.fact369 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic98 _ _ _ _ _ _ _ _ _ Shared00.fact143 Shared03.fact371 fact2299 Shared01.fact719
    («conditional_rule.product-first-countable-not-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ¬(PerfectlyNormalSpace (sp50)) :=
  have _h4645 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic28 _ _ Shared00.fact143 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : PreconnectedSpace (sp50) :=
  propLogic5 _ _ _ Shared03.fact351 Shared03.fact383 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h4650 : Nonempty (sp71) := condition1591
  have _h4651 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared03.fact338 («conditional_rule.product-path-connected» (X := (sp71)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact2303 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(LocallyConnectedSpace (sp50)) :=
  have _h4656 : Nonempty (sp71) := condition1591
  have _h4657 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic97 _ _ _ Shared03.fact390 («conditional_rule.product-locally-connected» (X := (sp71)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(LocallyPathConnectedSpace (sp50)) :=
  have _h4660 : Nonempty (sp71) := condition1591
  have _h4661 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared03.fact361 («conditional_rule.product-locally-path-connected» (X :=
    (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact2306 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic167 _ _ _ Shared00.fact187 Shared01.fact706
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic1 _ _ fact2308 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h4670 : Nonempty (sp71) := condition1591
  have _h4671 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact186 («conditional_rule.product-strongly-connected» (X := (sp71))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  have _h4674 : Nonempty (sp71) := condition1591
  have _h4675 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact173 («conditional_rule.product-totally-path-disconnected» (X :=
    (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(TotallyDisconnectedSpace (sp50)) :=
  have _h4678 : Nonempty (sp71) := condition1591
  have _h4679 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact189 («conditional_rule.product-totally-disconnected» (X :=
    (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(TotallySeparatedSpace (sp50)) :=
  have _h4682 : Nonempty (sp71) := condition1591
  have _h4683 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact191 («conditional_rule.product-totally-separated» (X := (sp71))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h4686 : Nonempty (sp71) := condition1591
  have _h4687 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact195 («conditional_rule.product-zero-dimensional» (X := (sp71)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  have _h4690 : Nonempty (sp71) := condition1591
  have _h4691 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact184 («conditional_rule.product-scattered» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(DiscreteTopology (sp50)) :=
  have _h4694 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic28 _ _ Shared00.fact159 («conditional_rule.product-discrete-first-factor» (X := (sp71))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  have _h4697 : Nonempty (sp71) := condition1591
  have _h4698 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact144 («conditional_rule.product-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  have _h4701 : Nonempty (sp71) := condition1591
  have _h4702 : Nonempty TopologyByExample.WarsawCircle := condition1465
  propLogic100 _ _ _ Shared00.fact145 («conditional_rule.product-completely-metrizable» (X :=
    (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic99 _ _ _ _ _ Shared00.fact141 Shared03.fact387
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : CompactSpace (sp50) :=
  propLogic5 _ _ _ Shared00.fact141 Shared03.fact378 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ParacompactSpace (sp50) :=
  propLogic101 _ _ _ Shared00.fact141 Shared03.fact394
    («conditional_rule.product-compact-paracompact» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

private theorem fact2322 : TopologyByExample.HasClosedPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(T0Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact412 («conditional_rule.wedge-t0» (X
    := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(T1Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact413 («conditional_rule.wedge-t1» (X
    := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(T2Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact414 («conditional_rule.wedge-t2» (X
    := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(T25Space (sp8)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact415
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact416
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : RegularSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact366 Shared00.fact424
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : CompletelyRegularSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact346 Shared00.fact404
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : NormalSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact363 Shared00.fact421
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : CompletelyNormalSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact344 Shared00.fact400
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : PreconnectedSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact351 Shared00.fact407
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact419
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h4745 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 fact2322 Shared03.fact351 Shared00.fact407
    Shared00.fact417 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact2339 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(DiscreteTopology (sp8)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact158 Shared00.fact411
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : CompactSpace (sp8) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact141 Shared00.fact397
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ParacompactSpace (sp8) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2322 Shared00.fact181 Shared00.fact423
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : T0Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact162 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : T1Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact167 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : T2Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact176 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : T25Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact192 Shared00.fact1066
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : TopologyByExample.FunctionallyHausdorffSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact163 Shared00.fact1052
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : RegularSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact366 Shared03.fact377
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : CompletelyRegularSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact346 Shared03.fact380
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : NormalSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact363 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : CompletelyNormalSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact344 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : PreconnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact351 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h4806 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared03.fact351 Shared03.fact383
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact2369 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(DiscreteTopology (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact158 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : CompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact141 Shared03.fact378
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ParacompactSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact373 Shared00.fact181 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : T0Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact162 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(T1Space (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(T2Space (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact765
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(T25Space (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(RegularSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(NormalSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact761
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : PreconnectedSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared03.fact351 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : LocallyConnectedSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact178 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h4867 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared03.fact351 Shared01.fact747
    Shared01.fact758 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact2399 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(DiscreteTopology (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact158 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : CompactSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact141 Shared01.fact736
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ParacompactSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared01.fact757 Shared00.fact181 Shared01.fact762
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y :=
    (TopologyByExample.OverlappingInterval)))

private theorem fact2413 : TopologyByExample.HasClosedPoint (sp29) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(T0Space (sp6)) :=
  propLogic47 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(T1Space (sp6)) :=
  propLogic1 _ _ fact2414 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp6)))

private theorem fact2416 : WeaklyLocallyCompactSpace (sp71) :=
  propLogic4 _ _ Shared00.fact141 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X := (sp71)))

private theorem fact2417 : WeaklyLocallyCompactSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 fact2416 Shared03.fact1047
    («conditional_rule.wedge-weakly-locally-compact» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2418 : WeaklyLocallyCompactSpace (sp6) :=
  propLogic81 _ _ _ fact2413 fact2417
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(RegularSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1018
    («conditional_rule.wedge-regular» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(RegularSpace (sp6)) :=
  propLogic84 _ _ _ fact2413 fact2419 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(T2Space (sp6)) :=
  propLogic39 _ _ _ fact2418 fact2420 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(T25Space (sp6)) :=
  propLogic1 _ _ fact2421 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic0 _ _ fact2422 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1019
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic120 _ _ _ fact2413 fact2424
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : NormalSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact363 Shared03.fact1037
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : NormalSpace (sp6) :=
  propLogic81 _ _ _ fact2413 fact2426 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1012
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic120 _ _ _ fact2413 fact2428 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic84 _ _ _ fact2413 fact2430 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : PreconnectedSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact351 Shared03.fact1022
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : PreconnectedSpace (sp6) :=
  propLogic61 _ _ _ fact2413 fact2432 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic84 _ _ _ fact2413 fact2434 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic120 _ _ _ fact2413 fact2436 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : LocallyConnectedSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact178 Shared03.fact1035
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : LocallyConnectedSpace (sp6) :=
  propLogic81 _ _ _ fact2413 fact2438 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic84 _ _ _ fact2413 fact2440
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic47 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic24 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact2443 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic47 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic47 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic0 _ _ fact2446 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic1 _ _ fact2421 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic47 _ _ fact2413 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic0 _ _ fact2414 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(DiscreteTopology (sp6)) :=
  propLogic0 _ _ fact2449 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic0 _ _ fact2420 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic8 _ _ _ fact2439 fact2441 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact158 Shared03.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic61 _ _ _ fact2413 fact2454
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : CompactSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact141 Shared03.fact1011
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : CompactSpace (sp6) :=
  propLogic61 _ _ _ fact2413 fact2456 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ParacompactSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact181 Shared03.fact1038
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ParacompactSpace (sp6) :=
  propLogic81 _ _ _ fact2413 fact2458 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : T0Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact162 Shared03.fact1029
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(T1Space (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1041
    («conditional_rule.wedge-t1» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(T2Space (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1042
    («conditional_rule.wedge-t2» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(T25Space (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1046
    («conditional_rule.wedge-urysohn» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  have _h5002 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared03.fact351 Shared03.fact1022
    Shared03.fact1032 («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact2466 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(DiscreteTopology (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 Shared03.fact1031 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2477 : TopologyByExample.HasClosedPoint (sp62) :=
  propLogic49 _ _ _ Shared01.fact1107 Shared03.fact337 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(T0Space (sp38)) :=
  propLogic47 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(T1Space (sp38)) :=
  propLogic1 _ _ fact2478 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(T2Space (sp38)) :=
  propLogic1 _ _ fact2479 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(T25Space (sp38)) :=
  propLogic1 _ _ fact2480 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic0 _ _ fact2481 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : RegularSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1091 Shared03.fact366 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : RegularSpace (sp38) :=
  propLogic81 _ _ _ fact2477 fact2483 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : CompletelyRegularSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1092 Shared03.fact346 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : CompletelyRegularSpace (sp38) :=
  propLogic61 _ _ _ fact2477 fact2485 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : NormalSpace (sp62) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact1085 Shared01.fact1091 Shared01.fact1116
    Shared03.fact363 Shared00.fact157
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (unitInterval)) (Y :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : NormalSpace (sp38) :=
  propLogic81 _ _ _ fact2477 fact2487 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared00.fact143 Shared01.fact1105 Shared01.fact1101
    Shared01.fact1083 («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic120 _ _ _ fact2477 fact2489 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(PerfectlyNormalSpace (sp62)) :=
  have _h5054 : Nonempty unitInterval := condition473
  propLogic28 _ _ Shared00.fact143 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic84 _ _ _ fact2477 fact2491 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : PreconnectedSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1094 Shared03.fact351 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : PreconnectedSpace (sp38) :=
  propLogic61 _ _ _ fact2477 fact2493 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h5063 : Nonempty unitInterval := condition473
  have _h5064 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared03.fact338 («conditional_rule.product-path-connected» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  propLogic84 _ _ _ fact2477 fact2495 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2495 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic120 _ _ _ fact2477 fact2497 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : LocallyConnectedSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1109 Shared00.fact178 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : LocallyConnectedSpace (sp38) :=
  propLogic81 _ _ _ fact2477 fact2499 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(LocallyPathConnectedSpace (sp62)) :=
  have _h5077 : Nonempty unitInterval := condition473
  have _h5078 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared03.fact361 («conditional_rule.product-locally-path-connected» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic84 _ _ _ fact2477 fact2501
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic47 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic24 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2504 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  propLogic47 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic47 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2507 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic1 _ _ fact2508 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic47 _ _ fact2477 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic0 _ _ fact2478 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(DiscreteTopology (sp38)) :=
  propLogic0 _ _ fact2510 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic0 _ _ fact2492 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic8 _ _ _ fact2500 fact2502 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic95 _ _ _ _ _ Shared01.fact1085 Shared00.fact158
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (unitInterval)) (Y :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic61 _ _ _ fact2477 fact2515
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : CompactSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1085 Shared00.fact141 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : CompactSpace (sp38) :=
  propLogic61 _ _ _ fact2477 fact2517 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ParacompactSpace (sp62) :=
  propLogic101 _ _ _ Shared01.fact1085 Shared00.fact181
    («conditional_rule.product-compact-paracompact» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ParacompactSpace (sp38) :=
  propLogic81 _ _ _ fact2477 fact2519 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : T0Space (sp62) :=
  propLogic49 _ _ _ Shared01.fact1119 Shared00.fact162 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : T1Space (sp62) :=
  propLogic49 _ _ _ Shared01.fact1105 Shared00.fact167 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : T2Space (sp62) :=
  propLogic49 _ _ _ Shared01.fact1104 Shared00.fact176 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : T25Space (sp62) :=
  propLogic49 _ _ _ Shared01.fact1123 Shared00.fact192 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic49 _ _ _ Shared01.fact1103 Shared00.fact163 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2501 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic194 _ _ _ Shared01.fact1117 Shared00.fact187
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (unitInterval)) (Y :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic1 _ _ fact2527 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h5134 : Nonempty unitInterval := condition473
  have _h5135 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact186 («conditional_rule.product-strongly-connected» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  have _h5138 : Nonempty unitInterval := condition473
  have _h5139 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact173 («conditional_rule.product-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(TotallyDisconnectedSpace (sp62)) :=
  have _h5142 : Nonempty unitInterval := condition473
  have _h5143 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact189 («conditional_rule.product-totally-disconnected» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(TotallySeparatedSpace (sp62)) :=
  have _h5146 : Nonempty unitInterval := condition473
  have _h5147 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact191 («conditional_rule.product-totally-separated» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(ZeroDimensionalSpace (sp62)) :=
  have _h5150 : Nonempty unitInterval := condition473
  have _h5151 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact195 («conditional_rule.product-zero-dimensional» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  have _h5154 : Nonempty unitInterval := condition473
  have _h5155 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact184 («conditional_rule.product-scattered» (X := (unitInterval)) (Y
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(DiscreteTopology (sp62)) :=
  have _h5158 : Nonempty (sp71) := condition1591
  propLogic28 _ _ Shared01.fact1083 («conditional_rule.product-discrete-first-factor» (X :=
    (unitInterval)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  have _h5161 : Nonempty unitInterval := condition473
  have _h5162 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact144 («conditional_rule.product-metrizable» (X := (unitInterval))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  have _h5165 : Nonempty unitInterval := condition473
  have _h5166 : Nonempty (sp71) := condition1591
  propLogic93 _ _ _ Shared00.fact145 («conditional_rule.product-completely-metrizable» (X :=
    (unitInterval)) (Y := (sp71)))

private theorem fact2538 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := (sp71)))

private theorem fact2539 : T0Space (TopologyByExample.OpenExtension (sp71)) :=
  propLogic14 _ _ Shared00.fact162 («conditional_rule.open-extension-t0» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : T0Space (sp9) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact162 fact2539
    («conditional_rule.wedge-t0» (X := (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2541 : ¬(T1Space (TopologyByExample.OpenExtension (sp71))) :=
  have _h5176 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(T1Space (sp9)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2538 fact2541 («conditional_rule.wedge-t1» (X :=
    (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2543 : ¬(T2Space (TopologyByExample.OpenExtension (sp71))) :=
  have _h5181 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(T2Space (sp9)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2538 fact2543 («conditional_rule.wedge-t2» (X :=
    (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2545 : ¬(T25Space (TopologyByExample.OpenExtension (sp71))) :=
  have _h5186 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(T25Space (sp9)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2538 fact2545 («conditional_rule.wedge-urysohn» (X :=
    (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2547 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (sp71))) :=
  have _h5191 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact2538 fact2547
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

private theorem fact2549 : ¬(RegularSpace (TopologyByExample.OpenExtension (sp71))) :=
  have _h5196 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(RegularSpace (sp9)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact2538 fact2549 («conditional_rule.wedge-regular» (X :=
    (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2551 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (sp71))) :=
  have _h5201 : Nonempty (sp71) := condition1591
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact2538 fact2551
    («conditional_rule.wedge-completely-regular» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

private theorem fact2553 : NormalSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : NormalSpace (sp9) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact363 fact2553
    («conditional_rule.wedge-normal» (X := (sp71)) (Y := (TopologyByExample.OpenExtension (sp71))))

private theorem fact2555 : CompletelyNormalSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic14 _ _ Shared03.fact344 («conditional_rule.open-extension-completely-normal» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : CompletelyNormalSpace (sp9) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact344 fact2555
    («conditional_rule.wedge-completely-normal» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

private theorem fact2558 : PreconnectedSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : PreconnectedSpace (sp9) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact351 fact2558
    («conditional_rule.wedge-connected» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TopologyByExample.PathPreconnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

private theorem fact2562 : LocallyConnectedSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic14 _ _ Shared00.fact178 («conditional_rule.open-extension-locally-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : LocallyConnectedSpace (sp9) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact178 fact2562
    («conditional_rule.wedge-locally-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

private theorem fact2566 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (sp71))) :=
  propLogic62 _ _ Shared00.fact189 («conditional_rule.open-extension-dispersion-point» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  have _h5233 : Nontrivial (sp71) := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact337 fact2538 Shared03.fact351 fact2558 fact2566
    («conditional_rule.wedge-not-biconnected-right» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic1 _ _ fact2567 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(DiscreteTopology (sp9)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

private theorem fact2578 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp71)))

private theorem fact2579 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (sp71)) :=
  propLogic3 _ _ fact2578 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact158 fact2579
    («conditional_rule.wedge-countably-metacompact» (X := (sp71)) (Y :=
    (TopologyByExample.OpenExtension (sp71))))

private theorem fact2581 : CompactSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : CompactSpace (sp9) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact141 fact2581
    («conditional_rule.wedge-compact» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

private theorem fact2583 : ParacompactSpace (TopologyByExample.OpenExtension (sp71)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ParacompactSpace (sp9) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact2538 Shared00.fact181 fact2583
    («conditional_rule.wedge-paracompact» (X := (sp71)) (Y := (TopologyByExample.OpenExtension
    (sp71))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : CompactSpace (sp47) :=
  propLogic61 _ _ _ Shared03.fact337 Shared00.fact141
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic12 _ _ _ Shared00.fact167 Shared00.fact173 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : T0Space (sp13) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact941 fact2048
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(T1Space (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2050 («conditional_rule.wedge-t1» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(T2Space (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2052 («conditional_rule.wedge-t2» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(T25Space (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2054 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2056
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(RegularSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2058 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2060
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(NormalSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2066 («conditional_rule.wedge-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2070
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2072
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : TopologyByExample.PathPreconnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : PreconnectedSpace (sp65) :=
  propLogic3 _ _ fact2597 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : PreconnectedSpace (sp13) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact437 fact2598
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact455 fact2597
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  have _h5303 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2601 («conditional_rule.wedge-arc-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : LocallyPathConnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : LocallyConnectedSpace (sp65) :=
  propLogic3 _ _ fact2603 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : LocallyConnectedSpace (sp13) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact417 fact2604
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  have _h5316 : Nonempty (ℕ → Bool) := condition290
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2607
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 fact2047 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic8 _ _ _ fact2600 fact2609 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact2605 fact2606 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2083
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2085
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2087
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2089
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic23 _ _ Shared00.fact78 («conditional_rule.closed-extension-scattered» (X := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2616 («conditional_rule.wedge-scattered» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(DiscreteTopology (sp65)) :=
  propLogic0 _ _ fact2089 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(DiscreteTopology (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2618 («conditional_rule.wedge-discrete» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 fact2047 fact2093 («conditional_rule.wedge-metrizable» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 fact2047 fact2095
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact445 fact2100
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : CompactSpace (sp13) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 fact2047 Shared03.fact442 fact2102
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ParacompactSpace (sp13) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 fact2047 Shared02.fact504 fact2104
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : T0Space (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1119 fact2048
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(T1Space (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2050 («conditional_rule.wedge-t1» (X :=
    (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(T2Space (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2052 («conditional_rule.wedge-t2» (X :=
    (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(T25Space (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2054 («conditional_rule.wedge-urysohn» (X
    := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2056
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(RegularSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2058 («conditional_rule.wedge-regular» (X
    := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2060
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(NormalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2066 («conditional_rule.wedge-normal» (X :=
    (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2070
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2072
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : PreconnectedSpace (sp36) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1094 fact2598
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1113 fact2597
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2601
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : LocallyConnectedSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1109 fact2604
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : LocallyPathConnectedSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1110 fact2603
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2607
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic8 _ _ _ fact2636 fact2641 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic8 _ _ _ fact2638 fact2641 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2083
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2085
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2087
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2089
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2616 («conditional_rule.wedge-scattered» (X
    := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(DiscreteTopology (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2618 («conditional_rule.wedge-discrete» (X
    := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 fact2047 fact2093 («conditional_rule.wedge-metrizable»
    (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 fact2047 fact2095
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1098 fact2100
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : CompactSpace (sp36) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1085 fact2102
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ParacompactSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 fact2047 Shared01.fact1112 fact2104
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y := (sp65)))

private theorem condition2655 : Nonempty TopologyByExample.CircleTwoOrigins := by
  have h5413 : Nonempty TopologyByExample.CircleTwoOrigins := inferInstance
  exact h5413

private theorem fact2656 : TopologyByExample.HasClosedPoint TopologyByExample.CircleTwoOrigins :=
  have _h5414 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  propLogic3 _ _ fact34 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact2657 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : CompactSpace TopologyByExample.CircleTwoOrigins :=
    TopologyByExample.CircleTwoOrigins.compactSpace

private theorem fact2660 : WeaklyLocallyCompactSpace TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact2659 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact2661 : WeaklyLocallyCompactSpace (sp48) :=
  propLogic81 _ _ _ fact2656 fact2660
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact2662 : ¬(TopologyByExample.SemiregularSpace
    TopologyByExample.CircleTwoOrigins) := TopologyByExample.CircleTwoOrigins.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(RegularSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2662 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(RegularSpace (sp48)) :=
  propLogic84 _ _ _ fact2656 fact2663 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(T2Space (sp48)) :=
  propLogic39 _ _ _ fact2661 fact2664 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact2665 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact2666 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ¬(CompletelyRegularSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2663 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic120 _ _ _ fact2656 fact2668
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact2670 : R0Space TopologyByExample.CircleTwoOrigins :=
  propLogic3 _ _ fact34 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(NormalSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic39 _ _ _ fact2670 fact2668 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(NormalSpace (sp48)) :=
  propLogic84 _ _ _ fact2656 fact2671 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(CompletelyNormalSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2671 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic120 _ _ _ fact2656 fact2673 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(PerfectlyNormalSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic1 _ _ fact2673 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic84 _ _ _ fact2656 fact2675 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact60 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : PreconnectedSpace TopologyByExample.CircleTwoOrigins :=
  propLogic3 _ _ fact2677 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : PreconnectedSpace (sp48) :=
  propLogic61 _ _ _ fact2656 fact2678 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic81 _ _ _ fact2656 fact2677 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic61 _ _ _ fact2656 fact60 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : LocallyConnectedSpace (sp48) :=
  propLogic81 _ _ _ fact2656 fact72 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : LocallyPathConnectedSpace (sp48) :=
  propLogic81 _ _ _ fact2656 fact62
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact2685 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact2688 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact2665 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ fact2656 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact2657 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact2691 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2664 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2694 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp48)))

private theorem fact2696 : CountablyCompactSpace TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact2659 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

private theorem fact2697 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact2696 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CircleTwoOrigins :=
  propLogic3 _ _ fact2697 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic61 _ _ _ fact2656 fact2698
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : CompactSpace (sp48) :=
  propLogic61 _ _ _ fact2656 fact2659 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ParacompactSpace TopologyByExample.CircleTwoOrigins :=
  propLogic4 _ _ fact2659 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ParacompactSpace (sp48) :=
  propLogic81 _ _ _ fact2656 fact2701 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : T0Space (sp24) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1109 fact35
    («conditional_rule.wedge-t0» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(T1Space (sp24)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1110 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(T2Space TopologyByExample.CircleTwoOrigins) :=
  propLogic39 _ _ _ fact2660 fact2663 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(T2Space (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2705 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(T25Space TopologyByExample.CircleTwoOrigins) :=
  propLogic1 _ _ fact2705 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(T25Space (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2707 («conditional_rule.wedge-urysohn» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2707 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 fact2656 fact2709
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(RegularSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2663 («conditional_rule.wedge-regular» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 fact2656 fact2668
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(NormalSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2671 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 fact2656 fact2673
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2675
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : PreconnectedSpace (sp24) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1100 fact2678
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1099 fact2677
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1097 fact60
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : LocallyConnectedSpace (sp24) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1107 fact72
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : LocallyPathConnectedSpace (sp24) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1106 fact62
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1105
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CircleTwoOrigins) :=
    TopologyByExample.CircleTwoOrigins.not_stronglyConnectedSpace

private theorem fact2723 : ¬(PreirreducibleSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2722 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.CircleTwoOrigins)))

private theorem fact2724 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.CircleTwoOrigins) :=
  propLogic1 _ _ fact2722 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CircleTwoOrigins) :=
  propLogic141 _ _ _ _ fact2677 fact2723 fact2724 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X :=
    (TopologyByExample.CircleTwoOrigins)) (h3 := h3))

private theorem condition2726 : Nontrivial TopologyByExample.SierpinskiCircle := by
  have h5548 : Nontrivial TopologyByExample.SierpinskiCircle :=
    TopologyByExample.SierpinskiCircle.nontrivial
  exact h5548

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h5549 : Nontrivial TopologyByExample.SierpinskiCircle := condition2726
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1100 fact2678 fact2725
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact2727 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2722
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact67
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TotallyDisconnectedSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic9 _ _ _ fact2678 fact66 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2731
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(TotallySeparatedSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic1 _ _ fact2705 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2733
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact65
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic11 _ _ _ fact2677 fact2722 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2736 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ¬(DiscreteTopology (sp24)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 fact2656 fact66 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2663 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 fact2656 fact2739 («conditional_rule.wedge-metrizable»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CircleTwoOrigins) :=
  propLogic0 _ _ fact2739 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 fact2656 fact2741
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1103 fact2698
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : CompactSpace (sp24) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1098 fact2659
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ParacompactSpace (sp24) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 fact2656 Shared03.fact1108 fact2701
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(T0Space (sp58)) :=
  have _h5588 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5589 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(T1Space (sp58)) :=
  have _h5592 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5593 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(T2Space (sp58)) :=
  have _h5596 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5597 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2705 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(T25Space (sp58)) :=
  have _h5600 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5601 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2707 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h5604 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5605 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2709 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(RegularSpace (sp58)) :=
  have _h5608 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5609 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2663 («conditional_rule.product-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h5612 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5613 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2668 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(NormalSpace (sp58)) :=
  have _h5616 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic28 _ _ fact2671 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(CompletelyNormalSpace (sp58)) :=
  have _h5619 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic28 _ _ fact2673 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h5622 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic28 _ _ fact2675 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : PreconnectedSpace (sp58) :=
  propLogic5 _ _ _ fact2678 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.CircleTwoOrigins)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic5 _ _ _ fact2677 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.CircleTwoOrigins))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : TopologyByExample.ArcConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact60 Shared02.fact871 (fun _ _ ↦ «conditional_rule.product-arc-connected» (X
    := (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : LocallyConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact72 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : LocallyPathConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact62 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : TopologyByExample.LocallyArcConnectedSpace (sp58) :=
  propLogic5 _ _ _ fact61 Shared02.fact873 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.CircleTwoOrigins)) (Y
    := (WithTopology (ℝ) ⊤)))

private theorem fact2762 : ¬(Subsingleton TopologyByExample.CircleTwoOrigins) :=
  propLogic1 _ _ fact66 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic167 _ _ _ fact2762 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact2763 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h5643 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5644 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2722 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h5647 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5648 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact67 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h5651 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5652 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2731 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h5655 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5656 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2733 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h5659 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5660 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact65 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  have _h5663 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5664 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2736 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : ¬(DiscreteTopology (sp58)) :=
  have _h5667 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic28 _ _ fact66 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h5670 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5671 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2739 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h5674 : Nonempty TopologyByExample.CircleTwoOrigins := condition2655
  have _h5675 : Nonempty (WithTopology (ℝ) ⊤) := condition1466
  propLogic100 _ _ _ fact2741 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic99 _ _ _ _ _ fact2659 Shared00.fact442
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : CompactSpace (sp58) :=
  propLogic5 _ _ _ fact2659 Shared00.fact428 (fun _ _ ↦ «conditional_rule.product-compact.forward»
    (X := (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : ParacompactSpace (sp58) :=
  propLogic101 _ _ _ fact2659 Shared00.fact451 («conditional_rule.product-compact-paracompact» (X
    := (TopologyByExample.CircleTwoOrigins)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CircleTwoOrigins) :=
  propLogic8 _ _ _ fact2677 fact2722 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.CircleTwoOrigins)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : T0Space (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1119 fact942
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(T1Space (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact945 («conditional_rule.wedge-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(T2Space (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact947 («conditional_rule.wedge-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : ¬(T25Space (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact949 («conditional_rule.wedge-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact941 fact951
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(RegularSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact953 («conditional_rule.wedge-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact941 fact955
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : NormalSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1111 fact957
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : CompletelyNormalSpace (sp18) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1090 fact959
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact1918
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : PreconnectedSpace (sp18) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1094 fact962
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1113 fact964
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1080 fact966
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : LocallyConnectedSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1109 fact968
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : LocallyPathConnectedSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1110 fact970
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : TopologyByExample.LocallyArcConnectedSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1081 fact972
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic8 _ _ _ fact2789 fact2794 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic8 _ _ _ fact2791 fact2794 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp18)))

private theorem fact2797 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))) :=
  have _h5725 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2797
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2799 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h5730 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2799
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2801 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h5735 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2801
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2803 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h5740 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2803
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2805 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  propLogic13 _ _ Shared03.fact35 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2805 («conditional_rule.wedge-scattered» (X
    := (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2807 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h5749 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(DiscreteTopology (sp18)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact941 fact2807 («conditional_rule.wedge-discrete» (X
    := (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2809 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))) :=
  have _h5754 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact941 fact2809 («conditional_rule.wedge-metrizable» (X
    := (unitInterval)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2811 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))) :=
  have _h5759 : Nonempty TopologyByExample.Butterfly := condition944
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact941 fact2811
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1098 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

private theorem fact2814 : CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : CompactSpace (sp18) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1085 fact2814
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ParacompactSpace (sp18) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact941 Shared01.fact1112 fact1939
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : TopologyByExample.HasDispersionPoint (sp65) :=
  propLogic64 _ _ Shared01.fact868 («conditional_rule.closed-extension-dispersion-point» (X := (ℕ →
    Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : TopologyByExample.BiconnectedSpace (sp65) :=
  propLogic3 _ _ fact2817 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : ¬(T0Space (sp70)) :=
  propLogic93 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(T1Space (sp70)) :=
  propLogic93 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : ¬(T2Space (sp70)) :=
  propLogic93 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(T25Space (sp70)) :=
  propLogic93 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : RegularSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact853 Shared03.fact704 («conditional_rule.sum-regular» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : CompletelyRegularSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact839 Shared03.fact681 («conditional_rule.sum-completely-regular»
    (X := (ℕ → Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : NormalSpace (sp70) :=
  propLogic137 _ _ _ Shared00.fact74 Shared03.fact696 («conditional_rule.sum-normal» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : CompletelyNormalSpace (sp70) :=
  propLogic137 _ _ _ Shared00.fact45 Shared03.fact676 («conditional_rule.sum-completely-normal» (X
    := (ℕ → Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : PerfectlyNormalSpace (sp70) :=
  propLogic137 _ _ _ fact2207 Shared03.fact675 («conditional_rule.sum-perfectly-normal» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : ¬(PreconnectedSpace (sp70)) :=
  have _h5795 : Nonempty (ℕ → Bool) := condition290
  have _h5796 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → Bool)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h5799 : Nonempty (ℕ → Bool) := condition290
  have _h5800 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → Bool)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact2830 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.sum-locally-connected» (X := (ℕ → Bool)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2833 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.sum-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic68 _ _ _ Shared00.fact71 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → Bool))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact2829 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact2835 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h5815 : Nonempty (ℕ → Bool) := condition290
  have _h5816 : Nonempty (WithTopology Bool ⊤) := condition441
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X := (ℕ → Bool))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (ℕ → Bool)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : ZeroDimensionalSpace (sp70) :=
  propLogic137 _ _ _ Shared00.fact93 Shared03.fact680 («conditional_rule.sum-zero-dimensional» (X
    := (ℕ → Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.sum-scattered» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : ¬(DiscreteTopology (sp70)) :=
  propLogic68 _ _ _ Shared01.fact835 («conditional_rule.sum-discrete» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (ℕ → Bool)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic93 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic137 _ _ _ Shared00.fact55 Shared03.fact1180
    («conditional_rule.sum-countably-metacompact» (X := (ℕ → Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2847 : CompactSpace (sp70) :=
  propLogic137 _ _ _ Shared01.fact843 Shared03.fact689 («conditional_rule.sum-compact» (X := (ℕ →
    Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2848 : ParacompactSpace (sp70) :=
  propLogic137 _ _ _ Shared00.fact75 Shared01.fact428 («conditional_rule.sum-paracompact» (X := (ℕ
    → Bool)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2849 : T0Space (sp57) :=
  propLogic137 _ _ _ Shared01.fact861 Shared02.fact1055 («conditional_rule.sum-t0» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2850 : T1Space (sp57) :=
  propLogic137 _ _ _ Shared01.fact829 Shared02.fact1038 («conditional_rule.sum-t1» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2851 : T2Space (sp57) :=
  propLogic137 _ _ _ Shared01.fact864 Shared02.fact1046 («conditional_rule.sum-t2» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : T25Space (sp57) :=
  propLogic137 _ _ _ Shared01.fact876 Shared02.fact1057 («conditional_rule.sum-urysohn» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : TopologyByExample.FunctionallyHausdorffSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact849 Shared02.fact1036
    («conditional_rule.sum-functionally-hausdorff» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : RegularSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact853 Shared02.fact1027 («conditional_rule.sum-regular» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : CompletelyRegularSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact839 Shared02.fact1028 («conditional_rule.sum-completely-regular»
    (X := (ℕ → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : NormalSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact74 Shared02.fact1047 («conditional_rule.sum-normal» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2857 : CompletelyNormalSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact45 Shared02.fact1026 («conditional_rule.sum-completely-normal» (X
    := (ℕ → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : PerfectlyNormalSpace (sp57) :=
  propLogic137 _ _ _ fact2207 Shared02.fact1025 («conditional_rule.sum-perfectly-normal» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem condition2859 : Nonempty TopologyByExample.PseudoArcConstruction.Space := by
  have h5862 : Nonempty TopologyByExample.PseudoArcConstruction.Space := inferInstance
  exact h5862

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : ¬(PreconnectedSpace (sp57)) :=
  have _h5861 : Nonempty (ℕ → Bool) := condition290
  have _h5863 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition2859
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h5866 : Nonempty (ℕ → Bool) := condition290
  have _h5867 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition2859
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact2861 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.sum-locally-connected» (X := (ℕ → Bool)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.sum-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact71 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → Bool))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact2860 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

private theorem fact2867 : ¬(TopologyByExample.HasCountableDispersionSet (sp57)) :=
  propLogic93 _ _ _ Shared02.fact1041 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℕ
    → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact2867 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h5884 : Nonempty (ℕ → Bool) := condition290
  have _h5885 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition2859
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : TopologyByExample.TotallyPathDisconnectedSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact871 Shared02.fact1037
    («conditional_rule.sum-totally-path-disconnected» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic93 _ _ _ Shared02.fact1051 («conditional_rule.sum-totally-disconnected» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2872 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic93 _ _ _ Shared02.fact1056 («conditional_rule.sum-totally-separated» (X := (ℕ → Bool))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic93 _ _ _ Shared02.fact1058 («conditional_rule.sum-zero-dimensional» (X := (ℕ → Bool)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.sum-scattered» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : ¬(DiscreteTopology (sp57)) :=
  propLogic68 _ _ _ Shared01.fact835 («conditional_rule.sum-discrete» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2876 : TopologicalSpace.MetrizableSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact73 Shared02.fact1022 («conditional_rule.sum-metrizable» (X := (ℕ
    → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2877 : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → Bool) :=
  propLogic14 _ _ Shared00.fact272 («conditional_rule.countable-power-completely-metrizable» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2878 : TopologicalSpace.IsCompletelyMetrizableSpace (sp57) :=
  propLogic137 _ _ _ fact2877 Shared02.fact1024 («conditional_rule.sum-completely-metrizable» (X :=
    (ℕ → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2879 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact55 Shared02.fact1031
    («conditional_rule.sum-countably-metacompact» (X := (ℕ → Bool)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2880 : CompactSpace (sp57) :=
  propLogic137 _ _ _ Shared01.fact843 Shared02.fact1021 («conditional_rule.sum-compact» (X := (ℕ →
    Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2881 : ParacompactSpace (sp57) :=
  propLogic137 _ _ _ Shared00.fact75 Shared02.fact1048 («conditional_rule.sum-paracompact» (X := (ℕ
    → Bool)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2882 : ¬(TopologyByExample.BiconnectedSpace (ℕ → Bool)) :=
  propLogic0 _ _ Shared00.fact49 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (ℕ
    → Bool)))

private theorem fact2883 : TopologyByExample.AdmitsTopologicalGroupStructure Bool :=
    TopologyByExample.PolishSpaces.bool_admitsTopologicalGroupStructure

private theorem fact2884 : TopologyByExample.BihomogeneousSpace Bool :=
  propLogic4 _ _ fact2883 (fun _ ↦
    «conditional_rule.admits-topological-group-structure-implies-bihomogeneous» (X := (Bool)))

private theorem fact2885 : TopologyByExample.HomogeneousSpace Bool :=
  propLogic4 _ _ fact2884 (fun _ ↦ «conditional_rule.bihomogeneous-implies-homogeneous» (X :=
    (Bool)))

private theorem fact2886 : TopologyByExample.HomogeneousSpace (ℕ → Bool) :=
  propLogic4 _ _ fact2885 (fun _ ↦ «conditional_rule.countable-power-homogeneous» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2887 : ¬(TopologyByExample.HasDispersionPoint (ℕ → Bool)) :=
  propLogic180 _ _ _ _ fact2886 Shared01.fact829 fact1341 (fun _ _ _ ↦
    «conditional_rule.homogeneous-has-dispersion-point-t1-implies-subsingleton» (X := (ℕ → Bool)))
-- 111110000010010000000000000000: wedge(closed-long-ray, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness92 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RadialPlane)))) := ⟨fact0, fact1,
    fact2, fact3, fact4, fact5, fact6, fact7, fact8, fact9, fact10, fact11, fact12, fact13, fact14,
    fact15, fact17, fact18, fact19, fact20, fact21, fact22, fact23, fact24, fact25, fact26, fact27,
    fact28, fact29, fact30⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises92 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RadialPlane)) = (fun i ↦ (9247 : Nat).testBit
    i.val) :=
  Core.mk_realises 9247 (dec_true fact0) (dec_true fact1) (dec_true fact2) (dec_true fact3)
    (dec_true fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_true fact10) (dec_false fact11) (dec_false fact12) (dec_true fact13)
    (dec_false fact14) (dec_false fact15) (dec_false fact17) (dec_false fact18) (dec_false fact19)
    (dec_false fact20) (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24)
    (dec_false fact25) (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29)
    (dec_false fact30)

/-- Existence of the indicated topological profile. -/
theorem existsRow92 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9247 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RadialPlane)), inferInstance, realises92⟩
-- 100000010011111000000000000000: wedge( open-extension( hewitt-star-doubled-circle), wedge(
--   rudin-arc-space, wedge( open-extension( circle-two-origins), continuum-cube)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness164 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))))) := ⟨fact39, fact40, fact41, fact42, fact43, fact44,
    fact45, fact49, fact50, fact51, fact55, fact59, fact71, fact76, fact80, fact81, fact84, fact85,
    fact83, fact86, fact87, fact88, fact89, fact90, fact91, fact92, fact93, fact95, fact97, fact99⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises164 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.CircleTwoOrigins)) (TopologyByExample.ContinuumCube)))) = (fun i ↦ (31873 :
    Nat).testBit i.val) :=
  Core.mk_realises 31873 (dec_true fact39) (dec_false fact40) (dec_false fact41) (dec_false fact42)
    (dec_false fact43) (dec_false fact44) (dec_false fact45) (dec_true fact49) (dec_false fact50)
    (dec_false fact51) (dec_true fact55) (dec_true fact59) (dec_true fact71) (dec_true fact76)
    (dec_true fact80) (dec_false fact81) (dec_false fact84) (dec_false fact85) (dec_false fact83)
    (dec_false fact86) (dec_false fact87) (dec_false fact88) (dec_false fact89) (dec_false fact90)
    (dec_false fact91) (dec_false fact92) (dec_false fact93) (dec_false fact95) (dec_false fact97)
    (dec_false fact99)

/-- Existence of the indicated topological profile. -/
theorem existsRow164 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31873
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.CircleTwoOrigins))
    (TopologyByExample.ContinuumCube)))), inferInstance, realises164⟩
-- 111101000010000010010000000000: bridge-tree-corkscrew-balogh

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness337 : (T0Space TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (T1Space
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (T2Space
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (T25Space
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.BridgeProfiles.CorkscrewBalogh))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.CorkscrewBalogh)) := ⟨fact102, fact101, fact100, fact104,
    fact105, fact103, fact106, fact108, fact109, fact112, fact114, fact116, fact117, fact118,
    fact119, fact120, fact113, fact121, fact115, fact122, fact125, fact126, fact127, fact128,
    fact129, fact131, fact132, fact110, fact133, fact134⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises337 : Core.studyRow (TopologyByExample.BridgeProfiles.CorkscrewBalogh) = (fun i ↦
    (590895 : Nat).testBit i.val) :=
  Core.mk_realises 590895 (dec_true fact102) (dec_true fact101) (dec_true fact100) (dec_true
    fact104) (dec_false fact105) (dec_true fact103) (dec_false fact106) (dec_false fact108)
    (dec_false fact109) (dec_false fact112) (dec_true fact114) (dec_false fact116) (dec_false
    fact117) (dec_false fact118) (dec_false fact119) (dec_false fact120) (dec_true fact113)
    (dec_false fact121) (dec_false fact115) (dec_true fact122) (dec_false fact125) (dec_false
    fact126) (dec_false fact127) (dec_false fact128) (dec_false fact129) (dec_false fact131)
    (dec_false fact132) (dec_false fact110) (dec_false fact133) (dec_false fact134)

/-- Existence of the indicated topological profile. -/
theorem existsRow337 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590895
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.CorkscrewBalogh), inferInstance, realises337⟩
-- 111111000010000010010000000000: bridge-tree-deleted-corkscrew-balogh

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness338 : (T0Space TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (T1Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (T2Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (T25Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧
    (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh)) := ⟨fact137, fact136, fact135,
    fact139, fact138, fact140, fact141, fact143, fact144, fact147, fact149, fact154, fact155,
    fact156, fact157, fact160, fact148, fact151, fact161, fact150, fact162, fact163, fact164,
    fact165, fact159, fact166, fact167, fact145, fact168, fact169⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises338 : Core.studyRow (TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh) =
    (fun i ↦ (590911 : Nat).testBit i.val) :=
  Core.mk_realises 590911 (dec_true fact137) (dec_true fact136) (dec_true fact135) (dec_true
    fact139) (dec_true fact138) (dec_true fact140) (dec_false fact141) (dec_false fact143)
    (dec_false fact144) (dec_false fact147) (dec_true fact149) (dec_false fact154) (dec_false
    fact155) (dec_false fact156) (dec_false fact157) (dec_false fact160) (dec_true fact148)
    (dec_false fact151) (dec_false fact161) (dec_true fact150) (dec_false fact162) (dec_false
    fact163) (dec_false fact164) (dec_false fact165) (dec_false fact159) (dec_false fact166)
    (dec_false fact167) (dec_false fact145) (dec_false fact168) (dec_false fact169)

/-- Existence of the indicated topological profile. -/
theorem existsRow338 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590911
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.DeletedCorkscrewBalogh), inferInstance, realises338⟩
-- 111111100010000010010000000000: bridge-tree-deleted-plank-balogh

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness339 : (T0Space TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (T1Space
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (T2Space
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (T25Space
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlankBalogh)) := ⟨fact172, fact171, fact170, fact175,
    fact176, fact174, fact173, fact177, fact178, fact179, fact181, fact186, fact187, fact188,
    fact189, fact192, fact180, fact183, fact195, fact182, fact196, fact197, fact198, fact199,
    fact191, fact201, fact202, fact203, fact193, fact200⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises339 : Core.studyRow (TopologyByExample.BridgeProfiles.DeletedPlankBalogh) = (fun i
    ↦ (590975 : Nat).testBit i.val) :=
  Core.mk_realises 590975 (dec_true fact172) (dec_true fact171) (dec_true fact170) (dec_true
    fact175) (dec_true fact176) (dec_true fact174) (dec_true fact173) (dec_false fact177)
    (dec_false fact178) (dec_false fact179) (dec_true fact181) (dec_false fact186) (dec_false
    fact187) (dec_false fact188) (dec_false fact189) (dec_false fact192) (dec_true fact180)
    (dec_false fact183) (dec_false fact195) (dec_true fact182) (dec_false fact196) (dec_false
    fact197) (dec_false fact198) (dec_false fact199) (dec_false fact191) (dec_false fact201)
    (dec_false fact202) (dec_false fact203) (dec_false fact193) (dec_false fact200)

/-- Existence of the indicated topological profile. -/
theorem existsRow339 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590975
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.DeletedPlankBalogh), inferInstance, realises339⟩
-- 111111110010000010010000000000: bridge-tree-plank-balogh

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness340 : (T0Space TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (T1Space
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (T2Space
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (T25Space
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (NormalSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BridgeProfiles.PlankBalogh) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(DiscreteTopology TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.BridgeProfiles.PlankBalogh))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.BridgeProfiles.PlankBalogh))
    ∧ (¬(CompactSpace TopologyByExample.BridgeProfiles.PlankBalogh)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.PlankBalogh)) := ⟨fact206, fact208, fact207, fact213, fact212,
    fact214, fact211, fact209, fact205, fact215, fact216, fact221, fact222, fact223, fact224,
    fact227, fact204, fact218, fact229, fact217, fact230, fact231, fact233, fact234, fact226,
    fact235, fact236, fact237, fact238, fact240⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises340 : Core.studyRow (TopologyByExample.BridgeProfiles.PlankBalogh) = (fun i ↦
    (591103 : Nat).testBit i.val) :=
  Core.mk_realises 591103 (dec_true fact206) (dec_true fact208) (dec_true fact207) (dec_true
    fact213) (dec_true fact212) (dec_true fact214) (dec_true fact211) (dec_true fact209) (dec_false
    fact205) (dec_false fact215) (dec_true fact216) (dec_false fact221) (dec_false fact222)
    (dec_false fact223) (dec_false fact224) (dec_false fact227) (dec_true fact204) (dec_false
    fact218) (dec_false fact229) (dec_true fact217) (dec_false fact230) (dec_false fact231)
    (dec_false fact233) (dec_false fact234) (dec_false fact226) (dec_false fact235) (dec_false
    fact236) (dec_false fact237) (dec_false fact238) (dec_false fact240)

/-- Existence of the indicated topological profile. -/
theorem existsRow340 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (591103
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.PlankBalogh), inferInstance, realises340⟩
-- 111111111010000010010000000000: bridge-tree-balogh

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness341 : (T0Space TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (T1Space
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (T2Space
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (T25Space
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (NormalSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.BaloghOnly)) := ⟨fact243, fact242, fact241, fact249, fact248,
    fact250, fact247, fact245, fact244, fact253, fact255, fact260, fact261, fact262, fact263,
    fact265, fact254, fact257, fact267, fact256, fact268, fact269, fact270, fact271, fact264,
    fact272, fact273, fact251, fact274, fact275⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises341 : Core.studyRow (TopologyByExample.BridgeProfiles.BaloghOnly) = (fun i ↦
    (591359 : Nat).testBit i.val) :=
  Core.mk_realises 591359 (dec_true fact243) (dec_true fact242) (dec_true fact241) (dec_true
    fact249) (dec_true fact248) (dec_true fact250) (dec_true fact247) (dec_true fact245) (dec_true
    fact244) (dec_false fact253) (dec_true fact255) (dec_false fact260) (dec_false fact261)
    (dec_false fact262) (dec_false fact263) (dec_false fact265) (dec_true fact254) (dec_false
    fact257) (dec_false fact267) (dec_true fact256) (dec_false fact268) (dec_false fact269)
    (dec_false fact270) (dec_false fact271) (dec_false fact264) (dec_false fact272) (dec_false
    fact273) (dec_false fact251) (dec_false fact274) (dec_false fact275)

/-- Existence of the indicated topological profile. -/
theorem existsRow341 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (591359
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.BaloghOnly), inferInstance, realises341⟩
-- 000001110000000000000000000100: indiscrete-loop-blowup(product(cantor-set, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness438 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp ((ℕ →
    Bool) × (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ →
    Bool) × (TopologyByExample.LongLine))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ →
    Bool) × (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool)
    × (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ →
    Bool) × (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((ℕ → Bool) × (TopologyByExample.LongLine))))) := ⟨fact277, fact278, fact279, fact280, fact281,
    fact283, fact285, fact287, fact289, fact292, fact295, fact297, fact299, fact301, fact303,
    fact304, fact305, fact306, fact307, fact308, fact309, fact310, fact311, fact312, fact313,
    fact314, fact315, fact317, fact319, fact321⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises438 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) ×
    (TopologyByExample.LongLine))) = (fun i ↦ (134217952 : Nat).testBit i.val) :=
  Core.mk_realises 134217952 (dec_false fact277) (dec_false fact278) (dec_false fact279) (dec_false
    fact280) (dec_false fact281) (dec_true fact283) (dec_true fact285) (dec_true fact287)
    (dec_false fact289) (dec_false fact292) (dec_false fact295) (dec_false fact297) (dec_false
    fact299) (dec_false fact301) (dec_false fact303) (dec_false fact304) (dec_false fact305)
    (dec_false fact306) (dec_false fact307) (dec_false fact308) (dec_false fact309) (dec_false
    fact310) (dec_false fact311) (dec_false fact312) (dec_false fact313) (dec_false fact314)
    (dec_false fact315) (dec_true fact317) (dec_false fact319) (dec_false fact321)

/-- Existence of the indicated topological profile. -/
theorem existsRow438 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217952 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((ℕ → Bool) × (TopologyByExample.LongLine))),
    inferInstance, realises438⟩
-- 111111111100000000000000000100: sum(rationals, bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness445 : (T0Space ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (T1Space ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (T2Space ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (T25Space ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (RegularSpace ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (CompletelyRegularSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (CompletelyNormalSpace ((ℚ) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (PerfectlyNormalSpace ((ℚ)
    ⊕ (TopologyByExample.BingHArcSpace))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallyDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace ((ℚ) ⊕
    (TopologyByExample.BingHArcSpace)))) := ⟨fact322, fact323, fact324, fact325, fact326, fact327,
    fact328, fact329, fact330, fact331, fact334, fact335, fact336, fact337, fact338, fact339,
    fact340, fact342, fact343, fact341, fact344, fact345, fact346, fact347, fact348, fact349,
    fact350, fact351, fact352, fact353⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises445 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.BingHArcSpace)) = (fun i ↦
    (134218751 : Nat).testBit i.val) :=
  Core.mk_realises 134218751 (dec_true fact322) (dec_true fact323) (dec_true fact324) (dec_true
    fact325) (dec_true fact326) (dec_true fact327) (dec_true fact328) (dec_true fact329) (dec_true
    fact330) (dec_true fact331) (dec_false fact334) (dec_false fact335) (dec_false fact336)
    (dec_false fact337) (dec_false fact338) (dec_false fact339) (dec_false fact340) (dec_false
    fact342) (dec_false fact343) (dec_false fact341) (dec_false fact344) (dec_false fact345)
    (dec_false fact346) (dec_false fact347) (dec_false fact348) (dec_false fact349) (dec_false
    fact350) (dec_true fact351) (dec_false fact352) (dec_false fact353)

/-- Existence of the indicated topological profile. -/
theorem existsRow445 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218751 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.BingHArcSpace)), inferInstance, realises445⟩
-- 100000010010000000000000000100: wedge(integer-broom, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness458 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact354, fact355, fact356, fact357, fact358,
    fact359, fact360, fact361, fact362, fact363, fact364, fact365, fact366, fact367, fact368,
    fact369, fact371, fact372, fact373, fact374, fact375, fact376, fact377, fact378, fact379,
    fact380, fact381, fact382, fact383, fact384⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises458 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134218881
    : Nat).testBit i.val) :=
  Core.mk_realises 134218881 (dec_true fact354) (dec_false fact355) (dec_false fact356) (dec_false
    fact357) (dec_false fact358) (dec_false fact359) (dec_false fact360) (dec_true fact361)
    (dec_false fact362) (dec_false fact363) (dec_true fact364) (dec_false fact365) (dec_false
    fact366) (dec_false fact367) (dec_false fact368) (dec_false fact369) (dec_false fact371)
    (dec_false fact372) (dec_false fact373) (dec_false fact374) (dec_false fact375) (dec_false
    fact376) (dec_false fact377) (dec_false fact378) (dec_false fact379) (dec_false fact380)
    (dec_false fact381) (dec_true fact382) (dec_false fact383) (dec_false fact384)

/-- Existence of the indicated topological profile. -/
theorem existsRow458 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218881 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises458⟩
-- 000001110000010000000000000100: sum( continuum-cube, indiscrete-loop-blowup(
--   bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness513 : (¬(T0Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(T1Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T2Space ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(T25Space ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (RegularSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (NormalSpace ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompactSpace ((TopologyByExample.ContinuumCube)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) :=
    ⟨fact386, fact388, fact390, fact392, fact394, fact396, fact398, fact400, fact401, fact402,
    fact405, fact406, fact407, fact409, fact411, fact413, fact414, fact415, fact416, fact417,
    fact418, fact419, fact420, fact421, fact422, fact423, fact424, fact426, fact428, fact430⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises513 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦
    (134226144 : Nat).testBit i.val) :=
  Core.mk_realises 134226144 (dec_false fact386) (dec_false fact388) (dec_false fact390) (dec_false
    fact392) (dec_false fact394) (dec_true fact396) (dec_true fact398) (dec_true fact400)
    (dec_false fact401) (dec_false fact402) (dec_false fact405) (dec_false fact406) (dec_false
    fact407) (dec_true fact409) (dec_false fact411) (dec_false fact413) (dec_false fact414)
    (dec_false fact415) (dec_false fact416) (dec_false fact417) (dec_false fact418) (dec_false
    fact419) (dec_false fact420) (dec_false fact421) (dec_false fact422) (dec_false fact423)
    (dec_false fact424) (dec_true fact426) (dec_false fact428) (dec_false fact430)

/-- Existence of the indicated topological profile. -/
theorem existsRow513 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226144 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))), inferInstance, realises513⟩
-- 000001111100010000000000000100: sum(indiscrete-pair, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness519 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyRegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (NormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (PerfectlyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(PreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))))
    ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))))
    ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact431, fact432,
    fact433, fact434, fact435, fact436, fact437, fact438, fact439, fact440, fact443, fact444,
    fact445, fact446, fact447, fact448, fact449, fact450, fact451, fact452, fact453, fact454,
    fact455, fact456, fact457, fact458, fact459, fact460, fact461, fact462⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises519 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134226912 : Nat).testBit i.val) :=
  Core.mk_realises 134226912 (dec_false fact431) (dec_false fact432) (dec_false fact433) (dec_false
    fact434) (dec_false fact435) (dec_true fact436) (dec_true fact437) (dec_true fact438) (dec_true
    fact439) (dec_true fact440) (dec_false fact443) (dec_false fact444) (dec_false fact445)
    (dec_true fact446) (dec_false fact447) (dec_false fact448) (dec_false fact449) (dec_false
    fact450) (dec_false fact451) (dec_false fact452) (dec_false fact453) (dec_false fact454)
    (dec_false fact455) (dec_false fact456) (dec_false fact457) (dec_false fact458) (dec_false
    fact459) (dec_true fact460) (dec_false fact461) (dec_false fact462)

/-- Existence of the indicated topological profile. -/
theorem existsRow519 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226912 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises519⟩
-- 111111111100010000000000000100: sum(unit-interval, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness520 : (T0Space ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧
    (T1Space ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (T2Space ((unitInterval)
    ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (NormalSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact463, fact464, fact465, fact466, fact467,
    fact468, fact469, fact470, fact471, fact472, fact474, fact475, fact476, fact477, fact478,
    fact479, fact480, fact482, fact483, fact481, fact484, fact485, fact486, fact487, fact488,
    fact489, fact490, fact491, fact492, fact493⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises520 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)) =
    (fun i ↦ (134226943 : Nat).testBit i.val) :=
  Core.mk_realises 134226943 (dec_true fact463) (dec_true fact464) (dec_true fact465) (dec_true
    fact466) (dec_true fact467) (dec_true fact468) (dec_true fact469) (dec_true fact470) (dec_true
    fact471) (dec_true fact472) (dec_false fact474) (dec_false fact475) (dec_false fact476)
    (dec_true fact477) (dec_false fact478) (dec_false fact479) (dec_false fact480) (dec_false
    fact482) (dec_false fact483) (dec_false fact481) (dec_false fact484) (dec_false fact485)
    (dec_false fact486) (dec_false fact487) (dec_false fact488) (dec_false fact489) (dec_false
    fact490) (dec_true fact491) (dec_false fact492) (dec_false fact493)

/-- Existence of the indicated topological profile. -/
theorem existsRow520 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226943 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises520⟩
-- 100000010010010000000000000100: wedge(poset-two-zeros, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness533 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact494, fact495, fact496, fact497, fact498,
    fact499, fact500, fact501, fact502, fact503, fact504, fact505, fact506, fact507, fact508,
    fact509, fact510, fact511, fact512, fact513, fact514, fact515, fact516, fact517, fact518,
    fact519, fact520, fact521, fact522, fact523⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises533 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦
    (134227073 : Nat).testBit i.val) :=
  Core.mk_realises 134227073 (dec_true fact494) (dec_false fact495) (dec_false fact496) (dec_false
    fact497) (dec_false fact498) (dec_false fact499) (dec_false fact500) (dec_true fact501)
    (dec_false fact502) (dec_false fact503) (dec_true fact504) (dec_false fact505) (dec_false
    fact506) (dec_true fact507) (dec_false fact508) (dec_false fact509) (dec_false fact510)
    (dec_false fact511) (dec_false fact512) (dec_false fact513) (dec_false fact514) (dec_false
    fact515) (dec_false fact516) (dec_false fact517) (dec_false fact518) (dec_false fact519)
    (dec_false fact520) (dec_true fact521) (dec_false fact522) (dec_false fact523)

/-- Existence of the indicated topological profile. -/
theorem existsRow533 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227073 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises533⟩
-- 000001110010010000000000000100: wedge( continuum-cube, indiscrete-loop-blowup(
--   bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness534 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) :=
    ⟨fact525, fact526, fact527, fact528, fact529, fact530, fact531, fact532, fact533, fact534,
    fact536, fact538, fact540, fact541, fact542, fact543, fact547, fact548, fact549, fact550,
    fact551, fact552, fact553, fact554, fact555, fact556, fact557, fact558, fact559, fact560⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises534 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦ (134227168 : Nat).testBit i.val) :=
  Core.mk_realises 134227168 (dec_false fact525) (dec_false fact526) (dec_false fact527) (dec_false
    fact528) (dec_false fact529) (dec_true fact530) (dec_true fact531) (dec_true fact532)
    (dec_false fact533) (dec_false fact534) (dec_true fact536) (dec_false fact538) (dec_false
    fact540) (dec_true fact541) (dec_false fact542) (dec_false fact543) (dec_false fact547)
    (dec_false fact548) (dec_false fact549) (dec_false fact550) (dec_false fact551) (dec_false
    fact552) (dec_false fact553) (dec_false fact554) (dec_false fact555) (dec_false fact556)
    (dec_false fact557) (dec_true fact558) (dec_false fact559) (dec_false fact560)

/-- Existence of the indicated topological profile. -/
theorem existsRow534 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227168 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))),
    inferInstance, realises534⟩
-- 111111110010010000000000000100: wedge(continuum-cube, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness535 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact561, fact562, fact563, fact564, fact565,
    fact566, fact567, fact568, fact569, fact570, fact571, fact572, fact573, fact574, fact575,
    fact576, fact577, fact578, fact579, fact580, fact581, fact582, fact583, fact584, fact585,
    fact586, fact587, fact588, fact589, fact590⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises535 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦
    (134227199 : Nat).testBit i.val) :=
  Core.mk_realises 134227199 (dec_true fact561) (dec_true fact562) (dec_true fact563) (dec_true
    fact564) (dec_true fact565) (dec_true fact566) (dec_true fact567) (dec_true fact568) (dec_false
    fact569) (dec_false fact570) (dec_true fact571) (dec_false fact572) (dec_false fact573)
    (dec_true fact574) (dec_false fact575) (dec_false fact576) (dec_false fact577) (dec_false
    fact578) (dec_false fact579) (dec_false fact580) (dec_false fact581) (dec_false fact582)
    (dec_false fact583) (dec_false fact584) (dec_false fact585) (dec_false fact586) (dec_false
    fact587) (dec_true fact588) (dec_false fact589) (dec_false fact590)

/-- Existence of the indicated topological profile. -/
theorem existsRow535 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227199 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises535⟩
-- 000000011010010000000000000100: wedge( sierpinski-space, indiscrete-loop-blowup(
--   bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness536 : (¬(T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))))) :=
    ⟨fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598, fact600, fact601,
    fact602, fact603, fact604, fact605, fact606, fact607, fact610, fact611, fact609, fact613,
    fact615, fact617, fact619, fact621, fact623, fact625, fact627, fact628, fact629, fact630⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises536 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦
    (134227328 : Nat).testBit i.val) :=
  Core.mk_realises 134227328 (dec_false fact591) (dec_false fact592) (dec_false fact593) (dec_false
    fact594) (dec_false fact595) (dec_false fact596) (dec_false fact597) (dec_true fact598)
    (dec_true fact600) (dec_false fact601) (dec_true fact602) (dec_false fact603) (dec_false
    fact604) (dec_true fact605) (dec_false fact606) (dec_false fact607) (dec_false fact610)
    (dec_false fact611) (dec_false fact609) (dec_false fact613) (dec_false fact615) (dec_false
    fact617) (dec_false fact619) (dec_false fact621) (dec_false fact623) (dec_false fact625)
    (dec_false fact627) (dec_true fact628) (dec_false fact629) (dec_false fact630)

/-- Existence of the indicated topological profile. -/
theorem existsRow536 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227328 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))), inferInstance, realises536⟩
-- 100000011010010000000000000100: wedge(sierpinski-space, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness537 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)))) :=
    ⟨fact631, fact632, fact633, fact634, fact635, fact636, fact637, fact638, fact639, fact640,
    fact641, fact642, fact643, fact644, fact645, fact646, fact648, fact649, fact647, fact650,
    fact651, fact652, fact653, fact654, fact655, fact656, fact657, fact658, fact659, fact660⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises537 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134227329 : Nat).testBit i.val) :=
  Core.mk_realises 134227329 (dec_true fact631) (dec_false fact632) (dec_false fact633) (dec_false
    fact634) (dec_false fact635) (dec_false fact636) (dec_false fact637) (dec_true fact638)
    (dec_true fact639) (dec_false fact640) (dec_true fact641) (dec_false fact642) (dec_false
    fact643) (dec_true fact644) (dec_false fact645) (dec_false fact646) (dec_false fact648)
    (dec_false fact649) (dec_false fact647) (dec_false fact650) (dec_false fact651) (dec_false
    fact652) (dec_false fact653) (dec_false fact654) (dec_false fact655) (dec_false fact656)
    (dec_false fact657) (dec_true fact658) (dec_false fact659) (dec_false fact660)

/-- Existence of the indicated topological profile. -/
theorem existsRow537 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227329 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.BingHBernsteinSpace)),
    inferInstance, realises537⟩
-- 111111111010010000000000000100: wedge(closed-long-ray, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness539 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.LongLine)))) := ⟨fact661, fact662,
    fact663, fact664, fact665, fact666, fact667, fact668, fact669, fact670, fact671, fact672,
    fact673, fact674, fact675, fact676, fact678, fact679, fact680, fact681, fact682, fact683,
    fact684, fact685, fact686, fact687, fact688, fact689, fact690, fact691⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises539 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.LongLine)) = (fun i ↦ (134227455 : Nat).testBit
    i.val) :=
  Core.mk_realises 134227455 (dec_true fact661) (dec_true fact662) (dec_true fact663) (dec_true
    fact664) (dec_true fact665) (dec_true fact666) (dec_true fact667) (dec_true fact668) (dec_true
    fact669) (dec_false fact670) (dec_true fact671) (dec_false fact672) (dec_false fact673)
    (dec_true fact674) (dec_false fact675) (dec_false fact676) (dec_false fact678) (dec_false
    fact679) (dec_false fact680) (dec_false fact681) (dec_false fact682) (dec_false fact683)
    (dec_false fact684) (dec_false fact685) (dec_false fact686) (dec_false fact687) (dec_false
    fact688) (dec_true fact689) (dec_false fact690) (dec_false fact691)

/-- Existence of the indicated topological profile. -/
theorem existsRow539 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227455 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.LongLine)), inferInstance, realises539⟩
-- 000001111110010000000000000100: indiscrete-loop-blowup(bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness540 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact385,
    fact387, fact389, fact391, fact393, fact395, fact397, fact399, fact599, fact692, fact535,
    fact537, fact539, fact408, fact410, fact412, fact544, fact545, fact608, fact612, fact614,
    fact616, fact618, fact620, fact622, fact624, fact626, fact425, fact427, fact429⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises540 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134227936 : Nat).testBit i.val) :=
  Core.mk_realises 134227936 (dec_false fact385) (dec_false fact387) (dec_false fact389) (dec_false
    fact391) (dec_false fact393) (dec_true fact395) (dec_true fact397) (dec_true fact399) (dec_true
    fact599) (dec_true fact692) (dec_true fact535) (dec_false fact537) (dec_false fact539)
    (dec_true fact408) (dec_false fact410) (dec_false fact412) (dec_false fact544) (dec_false
    fact545) (dec_false fact608) (dec_false fact612) (dec_false fact614) (dec_false fact616)
    (dec_false fact618) (dec_false fact620) (dec_false fact622) (dec_false fact624) (dec_false
    fact626) (dec_true fact425) (dec_false fact427) (dec_false fact429)

/-- Existence of the indicated topological profile. -/
theorem existsRow540 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227936 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHBernsteinSpace)), inferInstance,
    realises540⟩
-- 111111111110010000000000000100: wedge(unit-interval, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness541 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧
    (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace))))
    := ⟨fact693, fact694, fact695, fact696, fact697, fact698, fact699, fact700, fact701, fact702,
    fact703, fact704, fact705, fact706, fact707, fact708, fact709, fact710, fact711, fact712,
    fact713, fact714, fact715, fact716, fact717, fact718, fact719, fact720, fact721, fact722⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises541 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134227967 : Nat).testBit i.val) :=
  Core.mk_realises 134227967 (dec_true fact693) (dec_true fact694) (dec_true fact695) (dec_true
    fact696) (dec_true fact697) (dec_true fact698) (dec_true fact699) (dec_true fact700) (dec_true
    fact701) (dec_true fact702) (dec_true fact703) (dec_false fact704) (dec_false fact705)
    (dec_true fact706) (dec_false fact707) (dec_false fact708) (dec_false fact709) (dec_false
    fact710) (dec_false fact711) (dec_false fact712) (dec_false fact713) (dec_false fact714)
    (dec_false fact715) (dec_false fact716) (dec_false fact717) (dec_false fact718) (dec_false
    fact719) (dec_true fact720) (dec_false fact721) (dec_false fact722)

/-- Existence of the indicated topological profile. -/
theorem existsRow541 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227967 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.BingHBernsteinSpace)),
    inferInstance, realises541⟩
-- 000001111111010000000000000100: indiscrete-tail-blowup(uniform-cone(bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness553 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) := ⟨fact724, fact725, fact729, fact730, fact731,
    fact733, fact735, fact737, fact740, fact741, fact743, fact727, fact728, fact745, fact747,
    fact748, fact749, fact750, fact751, fact752, fact753, fact754, fact755, fact756, fact759,
    fact762, fact763, fact765, fact767, fact761⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises553 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦ (134229984
    : Nat).testBit i.val) :=
  Core.mk_realises 134229984 (dec_false fact724) (dec_false fact725) (dec_false fact729) (dec_false
    fact730) (dec_false fact731) (dec_true fact733) (dec_true fact735) (dec_true fact737) (dec_true
    fact740) (dec_true fact741) (dec_true fact743) (dec_true fact727) (dec_false fact728) (dec_true
    fact745) (dec_false fact747) (dec_false fact748) (dec_false fact749) (dec_false fact750)
    (dec_false fact751) (dec_false fact752) (dec_false fact753) (dec_false fact754) (dec_false
    fact755) (dec_false fact756) (dec_false fact759) (dec_false fact762) (dec_false fact763)
    (dec_true fact765) (dec_false fact767) (dec_false fact761)

/-- Existence of the indicated topological profile. -/
theorem existsRow553 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229984 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))), inferInstance, realises553⟩
-- 111111110011110000000000000100: wedge(continuum-cube, uniform-cone(bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness568 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) := ⟨fact769,
    fact771, fact773, fact775, fact777, fact778, fact779, fact780, fact781, fact782, fact783,
    fact784, fact786, fact787, fact788, fact790, fact793, fact794, fact795, fact796, fact797,
    fact798, fact799, fact800, fact801, fact802, fact803, fact804, fact805, fact806⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises568 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ContinuumCube) (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦ (134233343 : Nat).testBit i.val) :=
  Core.mk_realises 134233343 (dec_true fact769) (dec_true fact771) (dec_true fact773) (dec_true
    fact775) (dec_true fact777) (dec_true fact778) (dec_true fact779) (dec_true fact780) (dec_false
    fact781) (dec_false fact782) (dec_true fact783) (dec_true fact784) (dec_true fact786) (dec_true
    fact787) (dec_false fact788) (dec_false fact790) (dec_false fact793) (dec_false fact794)
    (dec_false fact795) (dec_false fact796) (dec_false fact797) (dec_false fact798) (dec_false
    fact799) (dec_false fact800) (dec_false fact801) (dec_false fact802) (dec_false fact803)
    (dec_true fact804) (dec_false fact805) (dec_false fact806)

/-- Existence of the indicated topological profile. -/
theorem existsRow568 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233343 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ContinuumCube)
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))), inferInstance,
    realises568⟩
-- 000001111111110000000000000100: indiscrete-loop-blowup(uniform-cone(bing-h-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness573 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))))) := ⟨fact807, fact808, fact809, fact810, fact811,
    fact812, fact813, fact814, fact815, fact816, fact817, fact818, fact819, fact820, fact821,
    fact822, fact823, fact824, fact825, fact826, fact827, fact828, fact829, fact830, fact832,
    fact834, fact835, fact836, fact837, fact833⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises573 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) = (fun i ↦ (134234080
    : Nat).testBit i.val) :=
  Core.mk_realises 134234080 (dec_false fact807) (dec_false fact808) (dec_false fact809) (dec_false
    fact810) (dec_false fact811) (dec_true fact812) (dec_true fact813) (dec_true fact814) (dec_true
    fact815) (dec_true fact816) (dec_true fact817) (dec_true fact818) (dec_true fact819) (dec_true
    fact820) (dec_false fact821) (dec_false fact822) (dec_false fact823) (dec_false fact824)
    (dec_false fact825) (dec_false fact826) (dec_false fact827) (dec_false fact828) (dec_false
    fact829) (dec_false fact830) (dec_false fact832) (dec_false fact834) (dec_false fact835)
    (dec_true fact836) (dec_false fact837) (dec_false fact833)

/-- Existence of the indicated topological profile. -/
theorem existsRow573 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134234080 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))), inferInstance, realises573⟩
-- 111111111111110000000000000100: uniform-cone(bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness574 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) ∧
    (PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact768, fact770, fact772, fact774, fact776,
    fact732, fact734, fact736, fact739, fact738, fact742, fact726, fact785, fact744, fact746,
    fact789, fact791, fact792, fact838, fact840, fact843, fact844, fact845, fact846, fact842,
    fact841, fact847, fact764, fact766, fact760⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises574 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134234111 : Nat).testBit i.val) :=
  Core.mk_realises 134234111 (dec_true fact768) (dec_true fact770) (dec_true fact772) (dec_true
    fact774) (dec_true fact776) (dec_true fact732) (dec_true fact734) (dec_true fact736) (dec_true
    fact739) (dec_true fact738) (dec_true fact742) (dec_true fact726) (dec_true fact785) (dec_true
    fact744) (dec_false fact746) (dec_false fact789) (dec_false fact791) (dec_false fact792)
    (dec_false fact838) (dec_false fact840) (dec_false fact843) (dec_false fact844) (dec_false
    fact845) (dec_false fact846) (dec_false fact842) (dec_false fact841) (dec_false fact847)
    (dec_true fact764) (dec_false fact766) (dec_false fact760)

/-- Existence of the indicated topological profile. -/
theorem existsRow574 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134234111 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.BingHBernsteinSpace)), inferInstance,
    realises574⟩
-- 000001111100011000000000000100: sum(indiscrete-pair, bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness586 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (RegularSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) := ⟨fact848, fact849, fact850, fact851, fact852, fact853,
    fact854, fact855, fact856, fact857, fact858, fact859, fact860, fact861, fact862, fact863,
    fact864, fact865, fact866, fact867, fact868, fact869, fact870, fact871, fact872, fact873,
    fact874, fact875, fact876, fact877⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises586 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)) =
    (fun i ↦ (134243296 : Nat).testBit i.val) :=
  Core.mk_realises 134243296 (dec_false fact848) (dec_false fact849) (dec_false fact850) (dec_false
    fact851) (dec_false fact852) (dec_true fact853) (dec_true fact854) (dec_true fact855) (dec_true
    fact856) (dec_true fact857) (dec_false fact858) (dec_false fact859) (dec_false fact860)
    (dec_true fact861) (dec_true fact862) (dec_false fact863) (dec_false fact864) (dec_false
    fact865) (dec_false fact866) (dec_false fact867) (dec_false fact868) (dec_false fact869)
    (dec_false fact870) (dec_false fact871) (dec_false fact872) (dec_false fact873) (dec_false
    fact874) (dec_true fact875) (dec_false fact876) (dec_false fact877)

/-- Existence of the indicated topological profile. -/
theorem existsRow586 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134243296 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)), inferInstance, realises586⟩
-- 000001111100011100000000000100: sum(double-pointed-reals, bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness630 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace))))
    ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(T2Space ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(T25Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.BingHArcSpace)))) := ⟨fact878, fact879, fact880, fact881, fact882,
    fact883, fact884, fact885, fact886, fact887, fact890, fact891, fact892, fact893, fact894,
    fact895, fact896, fact898, fact899, fact900, fact901, fact902, fact903, fact904, fact905,
    fact906, fact907, fact908, fact909, fact910⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises630 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingHArcSpace)) = (fun i ↦ (134276064 : Nat).testBit i.val) :=
  Core.mk_realises 134276064 (dec_false fact878) (dec_false fact879) (dec_false fact880) (dec_false
    fact881) (dec_false fact882) (dec_true fact883) (dec_true fact884) (dec_true fact885) (dec_true
    fact886) (dec_true fact887) (dec_false fact890) (dec_false fact891) (dec_false fact892)
    (dec_true fact893) (dec_true fact894) (dec_true fact895) (dec_false fact896) (dec_false
    fact898) (dec_false fact899) (dec_false fact900) (dec_false fact901) (dec_false fact902)
    (dec_false fact903) (dec_false fact904) (dec_false fact905) (dec_false fact906) (dec_false
    fact907) (dec_true fact908) (dec_false fact909) (dec_false fact910)

/-- Existence of the indicated topological profile. -/
theorem existsRow630 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134276064 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.BingHArcSpace)), inferInstance, realises630⟩
-- 111111111100011100000000000100: sum(bing-h-arc-space, bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness631 : (T0Space ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (T1Space ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (T2Space ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (T25Space ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (RegularSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (CompletelyRegularSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyNormalSpace ((TopologyByExample.BingHArcSpace)
    ⊕ (TopologyByExample.BingHArcSpace))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))
    ∧ (LocallyPathConnectedSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)))) := ⟨fact911, fact912, fact913, fact914, fact915, fact916,
    fact917, fact918, fact919, fact920, fact921, fact922, fact923, fact924, fact925, fact926,
    fact927, fact929, fact930, fact928, fact931, fact932, fact933, fact934, fact935, fact936,
    fact937, fact938, fact939, fact940⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises631 : Core.studyRow ((TopologyByExample.BingHArcSpace) ⊕
    (TopologyByExample.BingHArcSpace)) = (fun i ↦ (134276095 : Nat).testBit i.val) :=
  Core.mk_realises 134276095 (dec_true fact911) (dec_true fact912) (dec_true fact913) (dec_true
    fact914) (dec_true fact915) (dec_true fact916) (dec_true fact917) (dec_true fact918) (dec_true
    fact919) (dec_true fact920) (dec_false fact921) (dec_false fact922) (dec_false fact923)
    (dec_true fact924) (dec_true fact925) (dec_true fact926) (dec_false fact927) (dec_false
    fact929) (dec_false fact930) (dec_false fact928) (dec_false fact931) (dec_false fact932)
    (dec_false fact933) (dec_false fact934) (dec_false fact935) (dec_false fact936) (dec_false
    fact937) (dec_true fact938) (dec_false fact939) (dec_false fact940)

/-- Existence of the indicated topological profile. -/
theorem existsRow631 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134276095 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BingHArcSpace) ⊕ (TopologyByExample.BingHArcSpace)), inferInstance,
    realises631⟩
-- 100000011011111100000000000100: wedge(long-line, open-extension(butterfly-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness651 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) := ⟨fact943, fact946,
    fact948, fact950, fact952, fact954, fact956, fact958, fact960, fact961, fact963, fact965,
    fact967, fact969, fact971, fact973, fact975, fact976, fact977, fact978, fact979, fact980,
    fact981, fact982, fact983, fact984, fact985, fact988, fact989, fact990⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises651 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))) =
    (fun i ↦ (134282625 : Nat).testBit i.val) :=
  Core.mk_realises 134282625 (dec_true fact943) (dec_false fact946) (dec_false fact948) (dec_false
    fact950) (dec_false fact952) (dec_false fact954) (dec_false fact956) (dec_true fact958)
    (dec_true fact960) (dec_false fact961) (dec_true fact963) (dec_true fact965) (dec_true fact967)
    (dec_true fact969) (dec_true fact971) (dec_true fact973) (dec_false fact975) (dec_false
    fact976) (dec_false fact977) (dec_false fact978) (dec_false fact979) (dec_false fact980)
    (dec_false fact981) (dec_false fact982) (dec_false fact983) (dec_false fact984) (dec_false
    fact985) (dec_true fact988) (dec_false fact989) (dec_false fact990)

/-- Existence of the indicated topological profile. -/
theorem existsRow651 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282625 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))), inferInstance, realises651⟩
-- 000001111111111100000000000100: product(bing-h-arc-space, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness654 : (¬(T0Space ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.BingHArcSpace) × (WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool
    ⊤))) ∧ (NormalSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧
    (PreconnectedSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BingHArcSpace) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BingHArcSpace) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BingHArcSpace) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)))) := ⟨fact991, fact992, fact993,
    fact994, fact995, fact996, fact997, fact998, fact999, fact1000, fact1001, fact1002, fact1003,
    fact1004, fact1005, fact1007, fact1009, fact1010, fact1011, fact1012, fact1013, fact1014,
    fact1015, fact1016, fact1017, fact1018, fact1019, fact1020, fact1021, fact1022⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises654 : Core.studyRow ((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)) =
    (fun i ↦ (134283232 : Nat).testBit i.val) :=
  Core.mk_realises 134283232 (dec_false fact991) (dec_false fact992) (dec_false fact993) (dec_false
    fact994) (dec_false fact995) (dec_true fact996) (dec_true fact997) (dec_true fact998) (dec_true
    fact999) (dec_true fact1000) (dec_true fact1001) (dec_true fact1002) (dec_true fact1003)
    (dec_true fact1004) (dec_true fact1005) (dec_true fact1007) (dec_false fact1009) (dec_false
    fact1010) (dec_false fact1011) (dec_false fact1012) (dec_false fact1013) (dec_false fact1014)
    (dec_false fact1015) (dec_false fact1016) (dec_false fact1017) (dec_false fact1018) (dec_false
    fact1019) (dec_true fact1020) (dec_false fact1021) (dec_false fact1022)

/-- Existence of the indicated topological profile. -/
theorem existsRow654 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134283232 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BingHArcSpace) × (WithTopology Bool ⊤)), inferInstance, realises654⟩
-- 111111111110000000010000000100: wedge(bing-h-bernstein-space, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness762 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)))) := ⟨fact1023, fact1024, fact1025, fact1026,
    fact1027, fact1028, fact1029, fact1030, fact1031, fact1032, fact1033, fact1034, fact1035,
    fact1036, fact1037, fact1038, fact1040, fact1041, fact1042, fact1043, fact1044, fact1045,
    fact1046, fact1047, fact1048, fact1049, fact1050, fact1051, fact1052, fact1053⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises762 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BingHBernsteinSpace) (TopologyByExample.PseudoArcConstruction.Space)) = (fun
    i ↦ (134744063 : Nat).testBit i.val) :=
  Core.mk_realises 134744063 (dec_true fact1023) (dec_true fact1024) (dec_true fact1025) (dec_true
    fact1026) (dec_true fact1027) (dec_true fact1028) (dec_true fact1029) (dec_true fact1030)
    (dec_true fact1031) (dec_true fact1032) (dec_true fact1033) (dec_false fact1034) (dec_false
    fact1035) (dec_false fact1036) (dec_false fact1037) (dec_false fact1038) (dec_false fact1040)
    (dec_false fact1041) (dec_false fact1042) (dec_true fact1043) (dec_false fact1044) (dec_false
    fact1045) (dec_false fact1046) (dec_false fact1047) (dec_false fact1048) (dec_false fact1049)
    (dec_false fact1050) (dec_true fact1051) (dec_false fact1052) (dec_false fact1053)

/-- Existence of the indicated topological profile. -/
theorem existsRow762 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134744063 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BingHBernsteinSpace)
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises762⟩
-- 111111111100010000010000000100: sum(bing-h-bernstein-space, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness772 : (T0Space ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T1Space ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T2Space ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T25Space ((TopologyByExample.BingHBernsteinSpace)
    ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧
    (RegularSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧
    (NormalSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace
    ((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact1054, fact1055, fact1056, fact1057,
    fact1058, fact1059, fact1060, fact1061, fact1062, fact1063, fact1064, fact1065, fact1066,
    fact1067, fact1068, fact1069, fact1070, fact1071, fact1072, fact1073, fact1074, fact1075,
    fact1076, fact1077, fact1078, fact1079, fact1080, fact1081, fact1082, fact1083⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises772 : Core.studyRow ((TopologyByExample.BingHBernsteinSpace) ⊕
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134751231 : Nat).testBit i.val) :=
  Core.mk_realises 134751231 (dec_true fact1054) (dec_true fact1055) (dec_true fact1056) (dec_true
    fact1057) (dec_true fact1058) (dec_true fact1059) (dec_true fact1060) (dec_true fact1061)
    (dec_true fact1062) (dec_true fact1063) (dec_false fact1064) (dec_false fact1065) (dec_false
    fact1066) (dec_true fact1067) (dec_false fact1068) (dec_false fact1069) (dec_false fact1070)
    (dec_false fact1071) (dec_false fact1072) (dec_true fact1073) (dec_false fact1074) (dec_false
    fact1075) (dec_false fact1076) (dec_false fact1077) (dec_false fact1078) (dec_false fact1079)
    (dec_false fact1080) (dec_true fact1081) (dec_false fact1082) (dec_false fact1083)

/-- Existence of the indicated topological profile. -/
theorem existsRow772 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751231 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BingHBernsteinSpace) ⊕ (TopologyByExample.BingHBernsteinSpace)),
    inferInstance, realises772⟩
-- 110000000010010000010000000100: wedge(cofinite-naturals, bing-h-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness773 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.BingHBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.BingHBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)))) := ⟨fact1084, fact1085, fact1086, fact1087,
    fact1088, fact1089, fact1090, fact1091, fact1092, fact1093, fact1094, fact1095, fact1096,
    fact1097, fact1098, fact1099, fact1100, fact1101, fact1102, fact1103, fact1104, fact1105,
    fact1106, fact1107, fact1108, fact1109, fact1110, fact1111, fact1112, fact1113⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises773 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)) = (fun i ↦ (134751235 : Nat).testBit i.val) :=
  Core.mk_realises 134751235 (dec_true fact1084) (dec_true fact1085) (dec_false fact1086)
    (dec_false fact1087) (dec_false fact1088) (dec_false fact1089) (dec_false fact1090) (dec_false
    fact1091) (dec_false fact1092) (dec_false fact1093) (dec_true fact1094) (dec_false fact1095)
    (dec_false fact1096) (dec_true fact1097) (dec_false fact1098) (dec_false fact1099) (dec_false
    fact1100) (dec_false fact1101) (dec_false fact1102) (dec_true fact1103) (dec_false fact1104)
    (dec_false fact1105) (dec_false fact1106) (dec_false fact1107) (dec_false fact1108) (dec_false
    fact1109) (dec_false fact1110) (dec_true fact1111) (dec_false fact1112) (dec_false fact1113)

/-- Existence of the indicated topological profile. -/
theorem existsRow773 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751235 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.BingHBernsteinSpace)), inferInstance, realises773⟩
-- 111111111110010000010000000100: bing-h-bernstein-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness782 : (T0Space TopologyByExample.BingHBernsteinSpace) ∧ (T1Space
    TopologyByExample.BingHBernsteinSpace) ∧ (T2Space TopologyByExample.BingHBernsteinSpace) ∧
    (T25Space TopologyByExample.BingHBernsteinSpace) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.BingHBernsteinSpace) ∧
    (RegularSpace TopologyByExample.BingHBernsteinSpace) ∧ (CompletelyRegularSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (NormalSpace TopologyByExample.BingHBernsteinSpace) ∧
    (CompletelyNormalSpace TopologyByExample.BingHBernsteinSpace) ∧ (PerfectlyNormalSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (PreconnectedSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (LocallyConnectedSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BingHBernsteinSpace) ∧ (¬(CompactSpace
    TopologyByExample.BingHBernsteinSpace)) ∧ (¬(ParacompactSpace
    TopologyByExample.BingHBernsteinSpace)) := ⟨Shared00.fact19, Shared00.fact18, Shared00.fact17,
    Shared00.fact33, Shared00.fact20, Shared00.fact27, Shared00.fact13, Shared00.fact11,
    Shared00.fact10, Shared00.fact9, Shared00.fact14, Shared00.fact5, Shared00.fact6,
    Shared00.fact23, Shared00.fact24, Shared00.fact26, fact1114, Shared00.fact25, Shared00.fact31,
    Shared00.fact0, Shared00.fact28, Shared00.fact32, Shared00.fact34, Shared00.fact29,
    Shared00.fact3, Shared00.fact2, Shared00.fact8, Shared00.fact16, Shared00.fact7,
    Shared00.fact1⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises782 : Core.studyRow (TopologyByExample.BingHBernsteinSpace) = (fun i ↦ (134752255
    : Nat).testBit i.val) :=
  Core.mk_realises 134752255 (dec_true Shared00.fact19) (dec_true Shared00.fact18) (dec_true
    Shared00.fact17) (dec_true Shared00.fact33) (dec_true Shared00.fact20) (dec_true
    Shared00.fact27) (dec_true Shared00.fact13) (dec_true Shared00.fact11) (dec_true
    Shared00.fact10) (dec_true Shared00.fact9) (dec_true Shared00.fact14) (dec_false
    Shared00.fact5) (dec_false Shared00.fact6) (dec_true Shared00.fact23) (dec_false
    Shared00.fact24) (dec_false Shared00.fact26) (dec_false fact1114) (dec_false Shared00.fact25)
    (dec_false Shared00.fact31) (dec_true Shared00.fact0) (dec_false Shared00.fact28) (dec_false
    Shared00.fact32) (dec_false Shared00.fact34) (dec_false Shared00.fact29) (dec_false
    Shared00.fact3) (dec_false Shared00.fact2) (dec_false Shared00.fact8) (dec_true
    Shared00.fact16) (dec_false Shared00.fact7) (dec_false Shared00.fact1)

/-- Existence of the indicated topological profile. -/
theorem existsRow782 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134752255 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BingHBernsteinSpace), inferInstance, realises782⟩
-- 111101000010000010010000000100: bridge-tree-corkscrew

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness787 : (T0Space TopologyByExample.BridgeProfiles.Corkscrew) ∧ (T1Space
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (T2Space
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (T25Space
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Corkscrew) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.Corkscrew)) := ⟨fact1117, fact1116, fact1115, fact1119,
    fact1120, fact1118, fact1121, fact1123, fact1124, fact1125, fact1127, fact1129, fact1130,
    fact1131, fact1132, fact1133, fact1126, fact1134, fact1128, fact1135, fact1138, fact1139,
    fact1140, fact1141, fact1142, fact1144, fact1145, fact1146, fact1147, fact1148⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises787 : Core.studyRow (TopologyByExample.BridgeProfiles.Corkscrew) = (fun i ↦
    (134808623 : Nat).testBit i.val) :=
  Core.mk_realises 134808623 (dec_true fact1117) (dec_true fact1116) (dec_true fact1115) (dec_true
    fact1119) (dec_false fact1120) (dec_true fact1118) (dec_false fact1121) (dec_false fact1123)
    (dec_false fact1124) (dec_false fact1125) (dec_true fact1127) (dec_false fact1129) (dec_false
    fact1130) (dec_false fact1131) (dec_false fact1132) (dec_false fact1133) (dec_true fact1126)
    (dec_false fact1134) (dec_false fact1128) (dec_true fact1135) (dec_false fact1138) (dec_false
    fact1139) (dec_false fact1140) (dec_false fact1141) (dec_false fact1142) (dec_false fact1144)
    (dec_false fact1145) (dec_true fact1146) (dec_false fact1147) (dec_false fact1148)

/-- Existence of the indicated topological profile. -/
theorem existsRow787 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808623 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.Corkscrew), inferInstance, realises787⟩
-- 111111000010000010010000000100: bridge-tree-deleted-corkscrew

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01
