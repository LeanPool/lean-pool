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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : CompletelyNormalSpace (sp45) :=
  propLogic61 _ _ _ fact2224 Shared00.fact292
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic84 _ _ _ fact2224 Shared00.fact310
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(PreconnectedSpace (sp45)) :=
  propLogic120 _ _ _ fact2224 fact1996 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  propLogic84 _ _ _ fact2224 fact1999 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic120 _ _ _ fact2224 fact1998 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(LocallyConnectedSpace (sp45)) :=
  propLogic84 _ _ _ fact2224 Shared00.fact306
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic84 _ _ _ fact2224 Shared00.fact307
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic47 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic24 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact2241 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  propLogic47 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic47 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2244 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic1 _ _ fact2245 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic47 _ _ fact2224 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic0 _ _ fact2225 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(DiscreteTopology (sp45)) :=
  propLogic0 _ _ fact2238 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic0 _ _ fact2234 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic0 _ _ fact2250 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic61 _ _ _ fact2224 Shared00.fact297
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : CompactSpace (sp45) :=
  propLogic61 _ _ _ fact2224 Shared00.fact289 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ParacompactSpace (sp45) :=
  propLogic81 _ _ _ fact2224 Shared00.fact309
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp74)))

private theorem fact2255 : T0Space ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1119 fact217 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : T0Space (sp53) :=
  propLogic137 _ _ _ Shared01.fact1119 fact2255 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2257 : T1Space ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1105 fact168 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : T1Space (sp53) :=
  propLogic137 _ _ _ Shared01.fact1105 fact2257 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2259 : T2Space ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1104 fact140 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : T2Space (sp53) :=
  propLogic137 _ _ _ Shared01.fact1104 fact2259 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2261 : T25Space ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1123 fact230 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : T25Space (sp53) :=
  propLogic137 _ _ _ Shared01.fact1123 fact2261 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2263 : TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1103 fact235 («conditional_rule.sum-functionally-hausdorff» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : TopologyByExample.FunctionallyHausdorffSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1103 fact2263 («conditional_rule.sum-functionally-hausdorff» (X
    := (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2265 : RegularSpace ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1091 fact144 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : RegularSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1091 fact2265 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2267 : CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1092 fact150 («conditional_rule.sum-completely-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : CompletelyRegularSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1092 fact2267 («conditional_rule.sum-completely-regular» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2269 : NormalSpace ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1111 fact155 («conditional_rule.sum-normal» (X := (unitInterval))
    (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : NormalSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1111 fact2269 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : CompletelyNormalSpace TopologyByExample.DoubleArrow := by
  infer_instance

private theorem fact2272 : CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1090 fact2271 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : CompletelyNormalSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1090 fact2272 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2274 : PerfectlyNormalSpace ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))
    :=
  propLogic137 _ _ _ Shared01.fact1096 fact169 («conditional_rule.sum-perfectly-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : PerfectlyNormalSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1096 fact2274 («conditional_rule.sum-perfectly-normal» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem condition2276 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := by
  have h4755 : Nonempty unitInterval := condition1013
  let : Nonempty unitInterval := h4755
  have h4754 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := inferInstance
  exact h4754

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(PreconnectedSpace (sp53)) :=
  have _h4753 : Nonempty unitInterval := condition1013
  have _h4756 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h4759 : Nonempty unitInterval := condition1013
  have _h4760 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact2278 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

private theorem fact2280 : ¬(LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact189 («conditional_rule.sum-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic93 _ _ _ fact2280 («conditional_rule.sum-locally-connected» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DoubleArrow :=
  propLogic4 _ _ fact185 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(LocallyPathConnectedSpace TopologyByExample.DoubleArrow) :=
  propLogic7 _ _ _ fact2282 fact188 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.DoubleArrow)))

private theorem fact2284 : ¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact2283 («conditional_rule.sum-locally-path-connected» (X := (unitInterval))
    (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic93 _ _ _ fact2284 («conditional_rule.sum-locally-path-connected» (X := (unitInterval))
    (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DoubleArrow) :=
  propLogic0 _ _ fact2283 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.DoubleArrow)))

private theorem fact2287 : ¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact2286 («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic93 _ _ _ fact2287 («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact2277 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

private theorem fact2290 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic93 _ _ _ fact2290 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic12 _ _ _ fact2258 fact2291 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h4791 : Nonempty unitInterval := condition1013
  have _h4792 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2294 : ¬(TotallyDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic68 _ _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic93 _ _ _ fact2294 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2296 : ¬(TotallySeparatedSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic68 _ _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic93 _ _ _ fact2296 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2298 : ¬(ZeroDimensionalSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic68 _ _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic93 _ _ _ fact2298 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2300 : HereditarilyLindelofSpace TopologyByExample.DoubleArrow :=
    TopologyByExample.DoubleArrow.instHereditarilyLindelofSpace

private theorem fact2301 : ¬(Countable TopologyByExample.DoubleArrow) :=
    TopologyByExample.DoubleArrow.not_countable

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.DoubleArrow) :=
  propLogic27 _ _ _ fact2300 fact2301 (fun _ _ ↦
    «conditional_rule.hereditarily-lindelof-scattered-implies-countable» (X :=
    (TopologyByExample.DoubleArrow)))

private theorem fact2303 : ¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact2302 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic93 _ _ _ fact2303 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2305 : ¬(DiscreteTopology ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact188 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(DiscreteTopology (sp53)) :=
  propLogic93 _ _ _ fact2305 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2307 : ¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact187 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic93 _ _ _ fact2307 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DoubleArrow) :=
  propLogic0 _ _ fact187 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.DoubleArrow)))

private theorem fact2310 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))) :=
  propLogic93 _ _ _ fact2309 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic93 _ _ _ fact2310 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2312 : TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1098 fact1597 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1098 fact2312 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2314 : CompactSpace ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1085 fact142 («conditional_rule.sum-compact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : CompactSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1085 fact2314 («conditional_rule.sum-compact» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2316 : ParacompactSpace ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1112 fact1603 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ParacompactSpace (sp53) :=
  propLogic137 _ _ _ Shared01.fact1112 fact2316 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : T0Space (sp4) :=
  propLogic49 _ _ _ fact219 Shared02.fact1055 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : T1Space (sp4) :=
  propLogic49 _ _ _ fact223 Shared02.fact1038 (fun _ _ ↦ «conditional_rule.product-t1.forward» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : T2Space (sp4) :=
  propLogic49 _ _ _ fact227 Shared02.fact1046 (fun _ _ ↦ «conditional_rule.product-t2.forward» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : T25Space (sp4) :=
  propLogic49 _ _ _ fact232 Shared02.fact1057 (fun _ _ ↦ «conditional_rule.product-urysohn.forward»
    (X := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : TopologyByExample.FunctionallyHausdorffSpace (sp4) :=
  propLogic49 _ _ _ fact237 Shared02.fact1036 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : RegularSpace (sp4) :=
  propLogic49 _ _ _ fact146 Shared02.fact1027 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : CompletelyRegularSpace (sp4) :=
  propLogic49 _ _ _ fact152 Shared02.fact1028 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2325 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic3 _ _ fact171 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : NormalSpace (sp4) :=
  propLogic228 _ _ _ _ _ _ _ _ _ _ _ fact160 fact2325 Shared02.fact1021 Shared02.fact1027
    Shared02.fact1053 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2327 : CompactSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact142 Shared02.fact1021 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2328 : CompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  have _h4861 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := condition262
  propLogic4 _ _ fact2327 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : PerfectlyNormalSpace (sp4) :=
  propLogic229 _ _ _ _ _ _ _ _ fact2328 fact227 fact171 Shared02.fact1021 Shared02.fact1046
    Shared02.fact1025 Shared02.fact1053
    («conditional_rule.product-compact-perfectly-normal-second-countable-second» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : CompletelyNormalSpace (sp4) :=
  propLogic3 _ _ fact2329 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : PreconnectedSpace (sp4) :=
  propLogic49 _ _ _ fact177 Shared02.fact1029 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem condition2332 : Nonempty (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) := by
  have h4868 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := inferInstance
  exact h4868

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologyByExample.PathPreconnectedSpace (sp4)) :=
  have _h4869 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4870 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1050 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic0 _ _ fact2333 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(LocallyConnectedSpace (sp4)) :=
  have _h4875 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4876 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1032 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(LocallyPathConnectedSpace (sp4)) :=
  have _h4879 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4880 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1043 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic0 _ _ fact2336 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp4)))

private theorem fact2338 : ¬(Subsingleton (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic1 _ _ fact263 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic194 _ _ _ fact2338 Shared02.fact1049
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact2339 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  have _h4891 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4892 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1054 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2342 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic48 _ _ _ fact176 fact2338 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  have _h4897 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4898 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic68 _ _ _ fact2342 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TotallyDisconnectedSpace (sp4)) :=
  have _h4901 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4902 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1051 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TotallySeparatedSpace (sp4)) :=
  have _h4905 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4906 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1056 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(ZeroDimensionalSpace (sp4)) :=
  have _h4909 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4910 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1058 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  have _h4913 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4914 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic93 _ _ _ Shared02.fact1052 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2348 : ¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic100 _ _ _ fact187 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2349 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic32 _ _ fact2348 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

private theorem fact2350 : ¬(DiscreteTopology (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic0 _ _ fact2349 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(DiscreteTopology (sp4)) :=
  have _h4923 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic28 _ _ fact2350 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  have _h4926 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4927 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic68 _ _ _ fact2349 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2353 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) :=
  propLogic100 _ _ _ fact2309 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2354 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) :=
  propLogic32 _ _ fact2353 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  have _h4934 : Nonempty (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := condition2332
  have _h4935 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic68 _ _ _ fact2354 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic95 _ _ _ _ _ fact2328 Shared02.fact1031
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : CompactSpace (sp4) :=
  propLogic49 _ _ _ fact2328 Shared02.fact1021 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (TopologyByExample.UniformCone
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ParacompactSpace (sp4) :=
  propLogic101 _ _ _ fact2328 Shared02.fact1048 («conditional_rule.product-compact-paracompact» (X
    := (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : T0Space (sp44) :=
  propLogic105 _ _ fact2054 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(T1Space (sp44)) :=
  propLogic107 _ _ fact2065 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(T2Space (sp44)) :=
  propLogic32 _ _ fact2069 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(T25Space (sp44)) :=
  propLogic107 _ _ fact2071 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic107 _ _ fact2073 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(RegularSpace (sp44)) :=
  propLogic32 _ _ fact2078 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic107 _ _ fact2077 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(NormalSpace (sp44)) :=
  propLogic32 _ _ fact2068 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic32 _ _ fact2082 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic13 _ _ fact2084 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : PreconnectedSpace (sp44) :=
  propLogic3 _ _ fact2369 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic32 _ _ fact2089 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic32 _ _ fact2091 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact2373 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  have _h4976 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact2375 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h4981 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic1 _ _ fact2360 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic1 _ _ fact2360 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic1 _ _ fact2361 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(ZeroDimensionalSpace (sp44)) :=
  have _h4990 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  have _h4993 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic32 _ _ fact2110 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(DiscreteTopology (sp44)) :=
  propLogic0 _ _ fact2383 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic32 _ _ fact2112 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic105 _ _ fact2116 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : CompactSpace (sp44) :=
  have _h5004 : Nonempty TopologyByExample.DispersionTailOnePointNat := condition2055
  propLogic4 _ _ fact2052 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ParacompactSpace (sp44) :=
  propLogic14 _ _ fact2119 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : T0Space (sp36) :=
  propLogic105 _ _ fact2255 («conditional_rule.uniform-cone-t0» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : T1Space (sp36) :=
  propLogic105 _ _ fact2257 («conditional_rule.uniform-cone-t1» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : T2Space (sp36) :=
  propLogic4 _ _ fact2259 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : T25Space (sp36) :=
  propLogic105 _ _ fact2261 («conditional_rule.uniform-cone-urysohn» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : TopologyByExample.FunctionallyHausdorffSpace (sp36) :=
  propLogic105 _ _ fact2263 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : RegularSpace (sp36) :=
  propLogic4 _ _ fact2265 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : CompletelyRegularSpace (sp36) :=
  propLogic105 _ _ fact2267 («conditional_rule.uniform-cone-completely-regular» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

private theorem fact2396 : TopologyByExample.CountablyParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow)) :=
  propLogic137 _ _ _ Shared01.fact1097 fact158 («conditional_rule.sum-countably-paracompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : NormalSpace (sp36) :=
  propLogic80 _ _ _ fact2269 fact2396 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : PerfectlyNormalSpace (sp36) :=
  propLogic14 _ _ fact2274 («conditional_rule.uniform-cone-perfectly-normal» (X := ((unitInterval)
    ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : CompletelyNormalSpace (sp36) :=
  propLogic3 _ _ fact2398 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : PreconnectedSpace (sp36) :=
  propLogic3 _ _ fact2400 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : TopologyByExample.ArcConnectedSpace (sp36) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := ((unitInterval)
    ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic32 _ _ fact2280 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic32 _ _ fact2284 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact2404 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  have _h5043 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact2406 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h5048 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

private theorem fact2409 : ¬(Subsingleton (sp36)) :=
  propLogic1 _ _ fact2406 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic48 _ _ _ fact2400 fact2409 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp36)))

private theorem fact2411 : WeaklyLocallyCompactSpace (sp36) :=
  propLogic105 _ _ fact2314 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(ZeroDimensionalSpace (sp36)) :=
  have _h5058 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic212 _ _ _ _ fact2391 fact2411 fact2412 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic1 _ _ fact2413 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  have _h5064 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic32 _ _ fact2307 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(DiscreteTopology (sp36)) :=
  propLogic0 _ _ fact2416 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic32 _ _ fact2310 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic105 _ _ fact2312 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    ((unitInterval) ⊕ (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : CompactSpace (sp36) :=
  have _h5075 : Nonempty ((unitInterval) ⊕ (TopologyByExample.DoubleArrow)) := condition2276
  propLogic4 _ _ fact2314 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ParacompactSpace (sp36) :=
  propLogic14 _ _ fact2316 («conditional_rule.uniform-cone-paracompact» (X := ((unitInterval) ⊕
    (TopologyByExample.DoubleArrow))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(T0Space (sp69)) :=
  propLogic47 _ _ Shared00.fact68 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(T1Space (sp69)) :=
  propLogic1 _ _ fact2422 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : LocallyPathConnectedSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 Shared00.fact282
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared00.fact68
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(T2Space (sp69)) :=
  propLogic10 _ _ _ fact2424 fact2425 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(T25Space (sp69)) :=
  propLogic1 _ _ fact2426 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic0 _ _ fact2427 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : RegularSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 Shared01.fact852
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : CompletelyRegularSpace (sp69) :=
  propLogic61 _ _ _ Shared00.fact68 Shared01.fact838
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : NormalSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 Shared00.fact283
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : CompletelyNormalSpace (sp69) :=
  propLogic61 _ _ _ Shared00.fact68 Shared00.fact274
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : PerfectlyNormalSpace Bool :=
  propLogic4 _ _ Shared01.fact826 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal»
    (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : PerfectlyNormalSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 fact2433
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(PreconnectedSpace (sp69)) :=
  propLogic120 _ _ _ Shared00.fact68 Shared01.fact846
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.PathPreconnectedSpace (sp69)) :=
  propLogic84 _ _ _ Shared00.fact68 Shared00.fact38
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic120 _ _ _ Shared00.fact68 fact553
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : LocallyConnectedSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 Shared00.fact281
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic24 _ _ Shared00.fact68 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact2439 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  propLogic47 _ _ Shared00.fact68 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic47 _ _ Shared00.fact68
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic0 _ _ fact2442 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact2426 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic47 _ _ Shared00.fact68 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic0 _ _ fact2422 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact2445 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic0 _ _ fact2426 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic0 _ _ fact2448 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic61 _ _ _ Shared00.fact68 Shared00.fact277
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : CompactSpace (sp69) :=
  propLogic61 _ _ _ Shared00.fact68 Shared01.fact842
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ParacompactSpace (sp69) :=
  propLogic81 _ _ _ Shared00.fact68 Shared00.fact284
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : T0Space (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact860 Shared01.fact658
    («conditional_rule.wedge-t0» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(T1Space (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact659
    («conditional_rule.wedge-t1» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(T2Space (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact660
    («conditional_rule.wedge-t2» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(T25Space (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact664
    («conditional_rule.wedge-urysohn» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact638
    («conditional_rule.wedge-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(RegularSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact650
    («conditional_rule.wedge-regular» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact634
    («conditional_rule.wedge-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : NormalSpace (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact283 Shared01.fact647
    («conditional_rule.wedge-normal» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact633
    («conditional_rule.wedge-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact649
    («conditional_rule.wedge-perfectly-normal» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(PreconnectedSpace (sp21)) :=
  propLogic150 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact846
    («conditional_rule.wedge-connected» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.PathPreconnectedSpace (sp21)) :=
  propLogic124 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact38
    («conditional_rule.wedge-path-connected» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic150 _ _ _ _ _ Shared00.fact68 Shared01.fact639 fact553
    («conditional_rule.wedge-arc-connected» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : LocallyConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact281 Shared01.fact644
    («conditional_rule.wedge-locally-connected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : LocallyPathConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact282 Shared01.fact645
    («conditional_rule.wedge-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : TopologyByExample.LocallyArcConnectedSpace (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact280 Shared01.fact641
    («conditional_rule.wedge-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic0 _ _ fact2463 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic8 _ _ _ fact2466 fact2464 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic124 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact80
    («conditional_rule.wedge-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact662
    («conditional_rule.wedge-totally-path-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact661
    («conditional_rule.wedge-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact663
    («conditional_rule.wedge-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact665
    («conditional_rule.wedge-zero-dimensional» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact654
    («conditional_rule.wedge-scattered» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(DiscreteTopology (sp21)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact637
    («conditional_rule.wedge-discrete» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic125 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact646
    («conditional_rule.wedge-metrizable» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic122 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact631
    («conditional_rule.wedge-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic121 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact277 Shared01.fact636
    («conditional_rule.wedge-countably-metacompact» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : CompactSpace (sp21) :=
  propLogic121 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared01.fact842 Shared01.fact629
    («conditional_rule.wedge-compact» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ParacompactSpace (sp21) :=
  propLogic123 _ _ _ _ _ Shared00.fact68 Shared01.fact639 Shared00.fact284 Shared01.fact648
    («conditional_rule.wedge-paracompact» (X := (Bool)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(T0Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact807
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(T1Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact808
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(T2Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact809
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(T25Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(RegularSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : NormalSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1111 Shared00.fact797
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : CompletelyNormalSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1090 Shared00.fact775
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : PreconnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1094 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1113 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : TopologyByExample.ArcConnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1080 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : LocallyConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1109 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : LocallyPathConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1110 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : TopologyByExample.LocallyArcConnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1081 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic8 _ _ _ fact2494 fact2499 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic8 _ _ _ fact2496 fact2499 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(DiscreteTopology (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1098 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : CompactSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1085 Shared00.fact769
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ParacompactSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared00.fact782 Shared01.fact1112 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : T0Space (sp29) :=
  propLogic138 _ _ _ Shared00.fact302 Shared02.fact1055 («conditional_rule.sum-t0» (X := (sp74)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : T1Space (sp29) :=
  propLogic138 _ _ _ Shared00.fact301 Shared02.fact1038 («conditional_rule.sum-t1» (X := (sp74)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : T2Space (sp29) :=
  propLogic138 _ _ _ Shared00.fact300 Shared02.fact1046 («conditional_rule.sum-t2» (X := (sp74)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : T25Space (sp29) :=
  propLogic138 _ _ _ Shared00.fact316 Shared02.fact1057 («conditional_rule.sum-urysohn» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : TopologyByExample.FunctionallyHausdorffSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact303 Shared02.fact1036
    («conditional_rule.sum-functionally-hausdorff» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : RegularSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact311 Shared02.fact1027 («conditional_rule.sum-regular» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : CompletelyRegularSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact294 Shared02.fact1028 («conditional_rule.sum-completely-regular»
    (X := (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : NormalSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact308 Shared02.fact1047 («conditional_rule.sum-normal» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : CompletelyNormalSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact292 Shared02.fact1026 («conditional_rule.sum-completely-normal»
    (X := (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(PreconnectedSpace (sp29)) :=
  have _h5282 : Nonempty (sp74) := condition1388
  have _h5283 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  have _h5286 : Nonempty (sp74) := condition1388
  have _h5287 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact2524 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (sp74))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic0 _ _ fact2523 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp29)))

private theorem fact2530 : ¬(TopologyByExample.HasCountableDispersionSet (sp29)) :=
  propLogic97 _ _ _ Shared02.fact1041 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact2530 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  have _h5304 : Nonempty (sp74) := condition1388
  have _h5305 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : TopologyByExample.TotallyPathDisconnectedSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact314 Shared02.fact1037
    («conditional_rule.sum-totally-path-disconnected» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic97 _ _ _ Shared02.fact1051 («conditional_rule.sum-totally-disconnected» (X := (sp74)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic97 _ _ _ Shared02.fact1056 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic97 _ _ _ Shared02.fact1058 («conditional_rule.sum-zero-dimensional» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic97 _ _ _ Shared02.fact1052 («conditional_rule.sum-scattered» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(DiscreteTopology (sp29)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact297 Shared02.fact1031
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : CompactSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact289 Shared02.fact1021 («conditional_rule.sum-compact» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ParacompactSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact309 Shared02.fact1048 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : T0Space (sp6) :=
  propLogic138 _ _ _ fact218 Shared02.fact1055 («conditional_rule.sum-t0» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : T1Space (sp6) :=
  propLogic138 _ _ _ fact222 Shared02.fact1038 («conditional_rule.sum-t1» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : T2Space (sp6) :=
  propLogic138 _ _ _ fact226 Shared02.fact1046 («conditional_rule.sum-t2» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : T25Space (sp6) :=
  propLogic138 _ _ _ fact231 Shared02.fact1057 («conditional_rule.sum-urysohn» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : TopologyByExample.FunctionallyHausdorffSpace (sp6) :=
  propLogic138 _ _ _ fact236 Shared02.fact1036 («conditional_rule.sum-functionally-hausdorff» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : RegularSpace (sp6) :=
  propLogic138 _ _ _ fact145 Shared02.fact1027 («conditional_rule.sum-regular» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : CompletelyRegularSpace (sp6) :=
  propLogic138 _ _ _ fact151 Shared02.fact1028 («conditional_rule.sum-completely-regular» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : NormalSpace (sp6) :=
  propLogic138 _ _ _ fact156 Shared02.fact1047 («conditional_rule.sum-normal» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2552 : CompletelyNormalSpace ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact2271 Shared02.fact1026 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : CompletelyNormalSpace (sp6) :=
  propLogic138 _ _ _ fact2552 Shared02.fact1026 («conditional_rule.sum-completely-normal» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : PerfectlyNormalSpace (sp6) :=
  propLogic138 _ _ _ fact170 Shared02.fact1025 («conditional_rule.sum-perfectly-normal» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(PreconnectedSpace (sp6)) :=
  have _h5352 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := condition262
  have _h5353 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-connected» (X := ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  have _h5356 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := condition262
  have _h5357 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic0 _ _ fact2556 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1032 («conditional_rule.sum-locally-connected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1043 («conditional_rule.sum-locally-path-connected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1045 («conditional_rule.sum-locally-arc-connected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic0 _ _ fact2555 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp6)))

private theorem fact2562 : ¬(TopologyByExample.HasCountableDispersionSet (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1041 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic1 _ _ fact2562 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  have _h5374 : Nonempty ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) := condition262
  have _h5375 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition261
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

private theorem fact2565 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) :=
  propLogic138 _ _ _ fact2282 Shared02.fact1037 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.DoubleArrow)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : TopologyByExample.TotallyPathDisconnectedSpace (sp6) :=
  propLogic138 _ _ _ fact2565 Shared02.fact1037 («conditional_rule.sum-totally-path-disconnected»
    (X := ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1051 («conditional_rule.sum-totally-disconnected» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1056 («conditional_rule.sum-totally-separated» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1058 («conditional_rule.sum-zero-dimensional» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1052 («conditional_rule.sum-scattered» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(DiscreteTopology (sp6)) :=
  propLogic97 _ _ _ Shared02.fact1033 («conditional_rule.sum-discrete» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic100 _ _ _ fact2348 («conditional_rule.sum-metrizable» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic100 _ _ _ fact2353 («conditional_rule.sum-completely-metrizable» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic138 _ _ _ fact1598 Shared02.fact1031 («conditional_rule.sum-countably-metacompact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : CompactSpace (sp6) :=
  propLogic138 _ _ _ fact2327 Shared02.fact1021 («conditional_rule.sum-compact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ParacompactSpace (sp6) :=
  propLogic138 _ _ _ fact1604 Shared02.fact1048 («conditional_rule.sum-paracompact» (X :=
    ((TopologyByExample.DoubleArrow) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(T0Space (sp61)) :=
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (sp74)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(T1Space (sp61)) :=
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (sp74)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(T2Space (sp61)) :=
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (sp74)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(T25Space (sp61)) :=
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X := (sp74))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : RegularSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact311 Shared03.fact704 («conditional_rule.sum-regular» (X :=
    (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : CompletelyRegularSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact294 Shared03.fact681 («conditional_rule.sum-completely-regular»
    (X := (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : NormalSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact308 Shared03.fact696 («conditional_rule.sum-normal» (X := (sp74))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : CompletelyNormalSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact292 Shared03.fact676 («conditional_rule.sum-completely-normal» (X
    := (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(PreconnectedSpace (sp61)) :=
  have _h5422 : Nonempty (sp74) := condition1388
  have _h5423 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h5426 : Nonempty (sp74) := condition1388
  have _h5427 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact2588 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (sp74))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact2587 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact2593 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h5442 : Nonempty (sp74) := condition1388
  have _h5443 : Nonempty (WithTopology Bool ⊤) := condition439
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y := (WithTopology
    Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic97 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X := (sp74)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic97 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ZeroDimensionalSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact293 Shared03.fact680 («conditional_rule.sum-zero-dimensional» (X
    := (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic97 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(DiscreteTopology (sp61)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact297 Shared03.fact1180
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : CompactSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact289 Shared03.fact689 («conditional_rule.sum-compact» (X :=
    (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ParacompactSpace (sp61) :=
  propLogic138 _ _ _ Shared00.fact309 Shared01.fact428 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(T0Space (sp75)) :=
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X := (Bool)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(T1Space (sp75)) :=
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.sum-t1» (X := (Bool)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(T2Space (sp75)) :=
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.sum-t2» (X := (Bool)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(T25Space (sp75)) :=
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.sum-functionally-hausdorff» (X := (Bool))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : RegularSpace (sp75) :=
  propLogic138 _ _ _ Shared01.fact852 Shared02.fact1149 («conditional_rule.sum-regular» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : CompletelyRegularSpace (sp75) :=
  propLogic138 _ _ _ Shared01.fact838 Shared02.fact1136 («conditional_rule.sum-completely-regular»
    (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : NormalSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact283 Shared02.fact1147 («conditional_rule.sum-normal» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : CompletelyNormalSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact274 Shared02.fact1133 («conditional_rule.sum-completely-normal»
    (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : PerfectlyNormalSpace (sp75) :=
  propLogic138 _ _ _ fact2433 Shared02.fact1132 («conditional_rule.sum-perfectly-normal» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

private theorem condition2617 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h5490 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h5490
  have h5489 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h5490
    exact (inferInstance))
  exact h5489

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(PreconnectedSpace (sp75)) :=
  have _h5488 : Nonempty Bool := condition582
  have _h5491 : Nonempty (WithTopology (ℝ) ⊤) := condition2617
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  have _h5494 : Nonempty Bool := condition582
  have _h5495 : Nonempty (WithTopology (ℝ) ⊤) := condition2617
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact2619 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : LocallyConnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact281 Shared02.fact1143 («conditional_rule.sum-locally-connected»
    (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : LocallyPathConnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact282 Shared02.fact874
    («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : TopologyByExample.LocallyArcConnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact280 Shared02.fact873
    («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact2618 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic8 _ _ _ fact2621 fact2619 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h5510 : Nonempty Bool := condition582
  have _h5511 : Nonempty (WithTopology (ℝ) ⊤) := condition2617
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ZeroDimensionalSpace (sp75) :=
  propLogic138 _ _ _ Shared01.fact837 Shared02.fact1135 («conditional_rule.sum-zero-dimensional» (X
    := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(DiscreteTopology (sp75)) :=
  propLogic97 _ _ _ Shared02.fact877 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact277 Shared00.fact442
    («conditional_rule.sum-countably-metacompact» (X := (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : CompactSpace (sp75) :=
  propLogic138 _ _ _ Shared01.fact842 Shared00.fact428 («conditional_rule.sum-compact» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ParacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared00.fact284 Shared00.fact451 («conditional_rule.sum-paracompact» (X :=
    (Bool)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : T0Space (sp68) :=
  propLogic137 _ _ _ Shared01.fact861 Shared00.fact302 («conditional_rule.sum-t0» (X := (ℕ → Bool))
    (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : T1Space (sp68) :=
  propLogic137 _ _ _ Shared01.fact829 Shared00.fact301 («conditional_rule.sum-t1» (X := (ℕ → Bool))
    (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : T2Space (sp68) :=
  propLogic137 _ _ _ Shared01.fact864 Shared00.fact300 («conditional_rule.sum-t2» (X := (ℕ → Bool))
    (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : T25Space (sp68) :=
  propLogic137 _ _ _ Shared01.fact876 Shared00.fact316 («conditional_rule.sum-urysohn» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact849 Shared00.fact303
    («conditional_rule.sum-functionally-hausdorff» (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : RegularSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact853 Shared00.fact311 («conditional_rule.sum-regular» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : CompletelyRegularSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact839 Shared00.fact294 («conditional_rule.sum-completely-regular»
    (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : NormalSpace (sp68) :=
  propLogic137 _ _ _ Shared00.fact74 Shared00.fact308 («conditional_rule.sum-normal» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : CompletelyNormalSpace (sp68) :=
  propLogic137 _ _ _ Shared00.fact45 Shared00.fact292 («conditional_rule.sum-completely-normal» (X
    := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic93 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (ℕ → Bool)) (Y
    := (sp74)))

private theorem condition2648 : Nonempty (ℕ → Bool) := by
  have h5556 : Nonempty (ℕ → Bool) := inferInstance
  exact h5556

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(PreconnectedSpace (sp68)) :=
  have _h5557 : Nonempty (ℕ → Bool) := condition2648
  have _h5558 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h5561 : Nonempty (ℕ → Bool) := condition2648
  have _h5562 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2650 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared00.fact72 («conditional_rule.sum-locally-connected» (X := (ℕ → Bool)) (Y
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared00.fact70 («conditional_rule.sum-locally-path-connected» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared00.fact71 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → Bool))
    (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic0 _ _ fact2649 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact2655 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h5577 : Nonempty (ℕ → Bool) := condition2648
  have _h5578 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : TopologyByExample.TotallyPathDisconnectedSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact871 Shared00.fact314
    («conditional_rule.sum-totally-path-disconnected» (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : TotallyDisconnectedSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact868 Shared00.fact313 («conditional_rule.sum-totally-disconnected»
    (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : TotallySeparatedSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact873 Shared00.fact315 («conditional_rule.sum-totally-separated» (X
    := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ZeroDimensionalSpace (sp68) :=
  propLogic137 _ _ _ Shared00.fact93 Shared00.fact293 («conditional_rule.sum-zero-dimensional» (X
    := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic68 _ _ _ Shared00.fact78 («conditional_rule.sum-scattered» (X := (ℕ → Bool)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(DiscreteTopology (sp68)) :=
  propLogic68 _ _ _ Shared01.fact835 («conditional_rule.sum-discrete» (X := (ℕ → Bool)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic93 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (ℕ → Bool)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic93 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic137 _ _ _ Shared00.fact55 Shared00.fact297 («conditional_rule.sum-countably-metacompact»
    (X := (ℕ → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : CompactSpace (sp68) :=
  propLogic137 _ _ _ Shared01.fact843 Shared00.fact289 («conditional_rule.sum-compact» (X := (ℕ →
    Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ParacompactSpace (sp68) :=
  propLogic137 _ _ _ Shared00.fact75 Shared00.fact309 («conditional_rule.sum-paracompact» (X := (ℕ
    → Bool)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(PreconnectedSpace TopologyByExample.DoubleArrow) := by
  have h5603 : (PreconnectedSpace TopologyByExample.DoubleArrow) → (TopologicalSpace.SeparableSpace
    TopologyByExample.DoubleArrow) → (∃ o : LinearOrder TopologyByExample.DoubleArrow,
    @OrderTopology TopologyByExample.DoubleArrow _ o.toPreorder) → (SecondCountableTopology
    TopologyByExample.DoubleArrow) := by
    let X : Type _ := TopologyByExample.DoubleArrow
    intro h1 h2 h3
    let : PreconnectedSpace TopologyByExample.DoubleArrow := h1
    let : TopologicalSpace.SeparableSpace TopologyByExample.DoubleArrow := h2
    exact («conditional_rule.linearly-orderable-connected-separable-implies-second-countable» (X
    := X) (h3 := h3) : SecondCountableTopology TopologyByExample.DoubleArrow)
  have h5602 : ¬(PreconnectedSpace TopologyByExample.DoubleArrow) := propLogic85 (PreconnectedSpace
    TopologyByExample.DoubleArrow) (∃ o : LinearOrder TopologyByExample.DoubleArrow, @OrderTopology
    TopologyByExample.DoubleArrow _ o.toPreorder) (SecondCountableTopology
    TopologyByExample.DoubleArrow) (TopologicalSpace.SeparableSpace TopologyByExample.DoubleArrow)
    fact166 fact163 fact186 h5603
  exact h5602

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DoubleArrow) :=
  propLogic1 _ _ fact2669 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.DoubleArrow) :=
  propLogic0 _ _ fact2670 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.DoubleArrow) :=
  propLogic0 _ _ fact2669 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.DoubleArrow) :=
  propLogic1 _ _ fact2672 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DoubleArrow) :=
  propLogic1 _ _ fact2669 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.DoubleArrow)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ZeroDimensionalSpace TopologyByExample.DoubleArrow :=
  propLogic50 _ _ _ _ fact140 fact185 fact143 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (TopologyByExample.DoubleArrow)))

private theorem fact2676 : T0Space (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic14 _ _ Shared00.fact302 («conditional_rule.closed-extension-t0» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : T0Space (sp20) :=
  propLogic138 _ _ _ Shared00.fact302 fact2676 («conditional_rule.sum-t0» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2678 : ¬(T1Space (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5622 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(T1Space (sp20)) :=
  propLogic97 _ _ _ fact2678 («conditional_rule.sum-t1» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2680 : ¬(T2Space (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5627 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(T2Space (sp20)) :=
  propLogic97 _ _ _ fact2680 («conditional_rule.sum-t2» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2682 : ¬(T25Space (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic1 _ _ fact2680 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(T25Space (sp20)) :=
  propLogic97 _ _ _ fact2682 («conditional_rule.sum-urysohn» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2684 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic0 _ _ fact2682 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic97 _ _ _ fact2684 («conditional_rule.sum-functionally-hausdorff» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2686 : ¬(RegularSpace (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5640 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(RegularSpace (sp20)) :=
  propLogic97 _ _ _ fact2686 («conditional_rule.sum-regular» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2688 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic0 _ _ fact2686 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic97 _ _ _ fact2688 («conditional_rule.sum-completely-regular» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2690 : PreirreducibleSpace (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (sp74)))

private theorem fact2691 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic4 _ _ fact2690 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2692 : R0Space (sp74) :=
  propLogic3 _ _ Shared00.fact301 (fun _ ↦ «conditional_rule.t1-implies-r0» (X := (sp74)))

private theorem fact2693 : ¬(SecondCountableTopology (sp74)) :=
  propLogic1 _ _ Shared00.fact286 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X := (sp74)))

private theorem fact2694 : ¬(IndiscreteTopology (sp74)) :=
  propLogic0 _ _ fact2693 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp74)))

private theorem fact2695 : ¬(TopologyByExample.UltraconnectedSpace (sp74)) :=
  propLogic10 _ _ _ fact2692 fact2694 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X := (sp74)))

private theorem fact2696 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic13 _ _ fact2695 («conditional_rule.closed-extension-ultraconnected» (X := (sp74)))

private theorem fact2697 : ¬(NormalSpace (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic8 _ _ _ fact2691 fact2696 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(NormalSpace (sp20)) :=
  propLogic97 _ _ _ fact2697 («conditional_rule.sum-normal» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2699 : ¬(PreirreducibleSpace (sp74)) :=
  propLogic38 _ _ _ Shared00.fact300 Shared00.fact312 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (sp74)))

private theorem fact2700 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp74)) :=
  propLogic0 _ _ fact2699 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (sp74)))

private theorem fact2701 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic13 _ _ fact2700 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (sp74)))

private theorem fact2702 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic2 _ _ _ fact2690 fact2701 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic97 _ _ _ fact2702 («conditional_rule.sum-completely-normal» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2704 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5677 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic97 _ _ _ fact2704 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2706 : CompactSpace (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic14 _ _ Shared00.fact289 («conditional_rule.closed-extension-compact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : CompactSpace (sp20) :=
  propLogic138 _ _ _ Shared00.fact289 fact2706 («conditional_rule.sum-compact» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2708 : TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (sp74)) :=
  propLogic14 _ _ Shared00.fact304 («conditional_rule.closed-extension-scattered» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : TopologyByExample.ScatteredSpace (sp20) :=
  propLogic138 _ _ _ Shared00.fact304 fact2708 («conditional_rule.sum-scattered» (X := (sp74)) (Y
    := (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic169 _ _ _ fact2010 («conditional_rule.sum-strongly-connected-summands» (X := (sp74)) (Y
    := (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(PreconnectedSpace (sp20)) :=
  propLogic212 _ _ _ _ fact2707 fact2709 fact2710 (fun _ _ _ ↦
    «conditional_rule.compact-connected-scattered-implies-strongly-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic8 _ _ _ fact2709 fact2710 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic0 _ _ fact2712 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2716 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5702 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic97 _ _ _ fact2716 («conditional_rule.sum-locally-arc-connected» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic8 _ _ _ fact2709 fact2710 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact2718 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

private theorem fact2720 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic1 _ _ fact2678 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic97 _ _ _ fact2720 («conditional_rule.sum-totally-path-disconnected» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2722 : ¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5715 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic97 _ _ _ fact2722 («conditional_rule.sum-totally-disconnected» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2724 : ¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5720 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic97 _ _ _ fact2724 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2726 : ¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (sp74))) :=
  have _h5725 : Nonempty (sp74) := condition1388
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic97 _ _ _ fact2726 («conditional_rule.sum-zero-dimensional» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2728 : ¬(DiscreteTopology (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic0 _ _ fact2726 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(DiscreteTopology (sp20)) :=
  propLogic97 _ _ _ fact2728 («conditional_rule.sum-discrete» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2730 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (sp74))) :=
  propLogic0 _ _ fact2680 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic97 _ _ _ fact2730 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2732 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (sp74))) :=
  propLogic0 _ _ fact2730 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic97 _ _ _ fact2732 («conditional_rule.sum-completely-metrizable» (X := (sp74)) (Y :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2734 : CountablyCompactSpace (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic14 _ _ Shared00.fact295 («conditional_rule.closed-extension-countably-compact» (X :=
    (sp74)))

private theorem fact2735 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic4 _ _ fact2734 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2736 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic3 _ _ fact2735 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic138 _ _ _ Shared00.fact297 fact2736 («conditional_rule.sum-countably-metacompact» (X :=
    (sp74)) (Y := (TopologyByExample.ClosedExtension (sp74))))

private theorem fact2738 : ParacompactSpace (TopologyByExample.ClosedExtension (sp74)) :=
  propLogic4 _ _ fact2706 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ParacompactSpace (sp20) :=
  propLogic138 _ _ _ Shared00.fact309 fact2738 («conditional_rule.sum-paracompact» (X := (sp74)) (Y
    := (TopologyByExample.ClosedExtension (sp74))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : T0Space (sp47) :=
  propLogic138 _ _ _ Shared00.fact302 Shared03.fact1029 («conditional_rule.sum-t0» (X := (sp74)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(T1Space (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(T2Space (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(T25Space (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (sp74))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(RegularSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X := (sp74)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : NormalSpace (sp47) :=
  propLogic138 _ _ _ Shared00.fact308 Shared03.fact1037 («conditional_rule.sum-normal» (X :=
    (sp74)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem condition2750 : Nonempty TopologyByExample.PosetTwoZeros := by
  have h5774 : Nonempty TopologyByExample.PosetTwoZeros := inferInstance
  exact h5774

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(PreconnectedSpace (sp47)) :=
  have _h5773 : Nonempty (sp74) := condition1388
  have _h5775 : Nonempty TopologyByExample.PosetTwoZeros := condition2750
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  have _h5778 : Nonempty (sp74) := condition1388
  have _h5779 : Nonempty TopologyByExample.PosetTwoZeros := condition2750
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact2752 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(LocallyConnectedSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (sp74))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic0 _ _ fact2751 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact2757 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h5794 : Nonempty (sp74) := condition1388
  have _h5795 : Nonempty TopologyByExample.PosetTwoZeros := condition2750
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp74)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X := (sp74)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic97 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : TopologyByExample.ScatteredSpace (sp47) :=
  propLogic138 _ _ _ Shared00.fact304 Shared03.fact1006 («conditional_rule.sum-scattered» (X :=
    (sp74)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(DiscreteTopology (sp47)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic138 _ _ _ Shared00.fact297 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : CompactSpace (sp47) :=
  propLogic138 _ _ _ Shared00.fact289 Shared03.fact1011 («conditional_rule.sum-compact» (X :=
    (sp74)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : ParacompactSpace (sp47) :=
  propLogic138 _ _ _ Shared00.fact309 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : T0Space (sp70) :=
  propLogic138 _ _ _ Shared00.fact302 Shared01.fact1003 («conditional_rule.sum-t0» (X := (sp74)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(T1Space (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ¬(T2Space (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : ¬(T25Space (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (sp74))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : ¬(RegularSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (sp74)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : NormalSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact308 Shared01.fact1021 («conditional_rule.sum-normal» (X :=
    (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : CompletelyNormalSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact292 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X := (sp74)) (Y :=
    (Prop)))

private theorem condition2781 : Nonempty Prop := by
  have h5841 : Nonempty Prop := inferInstance
  exact h5841

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(PreconnectedSpace (sp70)) :=
  have _h5840 : Nonempty (sp74) := condition1388
  have _h5842 : Nonempty Prop := condition2781
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h5845 : Nonempty (sp74) := condition1388
  have _h5846 : Nonempty Prop := condition2781
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact2783 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact306 («conditional_rule.sum-locally-connected» (X := (sp74)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact307 («conditional_rule.sum-locally-path-connected» (X := (sp74))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact305 («conditional_rule.sum-locally-arc-connected» (X := (sp74))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact2782 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact2788 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h5861 : Nonempty (sp74) := condition1388
  have _h5862 : Nonempty Prop := condition2781
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1036 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1035 («conditional_rule.sum-totally-disconnected» (X := (sp74)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1037 («conditional_rule.sum-totally-separated» (X := (sp74)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic97 _ _ _ Shared01.fact1039 («conditional_rule.sum-zero-dimensional» (X := (sp74)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : TopologyByExample.ScatteredSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact304 Shared01.fact1008 («conditional_rule.sum-scattered» (X :=
    (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(DiscreteTopology (sp70)) :=
  propLogic100 _ _ _ Shared00.fact298 («conditional_rule.sum-discrete» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X := (sp74)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic100 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X := (sp74))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact297 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : CompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact289 Shared01.fact1012 («conditional_rule.sum-compact» (X :=
    (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ParacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact309 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (sp74)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : T0Space (sp33) :=
  propLogic138 _ _ _ Shared01.fact860 Shared03.fact902 («conditional_rule.sum-t0» (X := (Bool)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(T1Space (sp33)) :=
  propLogic97 _ _ _ Shared03.fact903 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(T2Space (sp33)) :=
  propLogic97 _ _ _ Shared03.fact904 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : ¬(T25Space (sp33)) :=
  propLogic97 _ _ _ Shared03.fact908 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact884 («conditional_rule.sum-functionally-hausdorff» (X := (Bool))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : ¬(RegularSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact899 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact880 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : NormalSpace (sp33) :=
  propLogic138 _ _ _ Shared00.fact283 Shared03.fact895 («conditional_rule.sum-normal» (X := (Bool))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact879 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact898 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : CompactSpace (sp33) :=
  propLogic138 _ _ _ Shared01.fact842 Shared03.fact875 («conditional_rule.sum-compact» (X :=
    (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : TopologyByExample.ScatteredSpace (sp33) :=
  propLogic138 _ _ _ Shared01.fact859 Shared03.fact870 («conditional_rule.sum-scattered» (X :=
    (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic169 _ _ _ Shared00.fact80 («conditional_rule.sum-strongly-connected-summands» (X :=
    (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : ¬(PreconnectedSpace (sp33)) :=
  propLogic212 _ _ _ _ fact2812 fact2813 fact2814 (fun _ _ _ ↦
    «conditional_rule.compact-connected-scattered-implies-strongly-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic8 _ _ _ fact2813 fact2814 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact2816 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : LocallyConnectedSpace (sp33) :=
  propLogic138 _ _ _ Shared00.fact281 Shared03.fact892 («conditional_rule.sum-locally-connected» (X
    := (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact893 («conditional_rule.sum-locally-path-connected» (X := (Bool))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact890 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic8 _ _ _ fact2818 fact2814 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic8 _ _ _ fact2818 fact2819 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact906 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact905 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact907 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact909 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(DiscreteTopology (sp33)) :=
  propLogic97 _ _ _ Shared03.fact872 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact894 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic97 _ _ _ Shared03.fact876 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic138 _ _ _ Shared00.fact277 Shared03.fact883
    («conditional_rule.sum-countably-metacompact» (X := (Bool)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ParacompactSpace (sp33) :=
  propLogic138 _ _ _ Shared00.fact284 Shared03.fact896 («conditional_rule.sum-paracompact» (X :=
    (Bool)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : T0Space (sp73) :=
  propLogic14 _ _ Shared01.fact860 («conditional_rule.closed-extension-t0» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2833 : T0Space (sp66) :=
  propLogic138 _ _ _ Shared01.fact860 fact2832 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(T1Space (sp73)) :=
  have _h5952 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : ¬(T1Space (sp66)) :=
  propLogic97 _ _ _ fact2834 («conditional_rule.sum-t1» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : ¬(T2Space (sp73)) :=
  have _h5957 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : ¬(T2Space (sp66)) :=
  propLogic97 _ _ _ fact2836 («conditional_rule.sum-t2» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : ¬(T25Space (sp73)) :=
  propLogic1 _ _ fact2836 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(T25Space (sp66)) :=
  propLogic97 _ _ _ fact2838 («conditional_rule.sum-urysohn» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic0 _ _ fact2838 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  propLogic97 _ _ _ fact2840 («conditional_rule.sum-functionally-hausdorff» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : ¬(RegularSpace (sp73)) :=
  have _h5970 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : ¬(RegularSpace (sp66)) :=
  propLogic97 _ _ _ fact2842 («conditional_rule.sum-regular» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic0 _ _ fact2842 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : ¬(CompletelyRegularSpace (sp66)) :=
  propLogic97 _ _ _ fact2844 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y := (sp73)))

private theorem fact2846 : PreirreducibleSpace (sp73) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2847 : TopologyByExample.StronglyConnectedSpace (sp73) :=
  propLogic4 _ _ fact2846 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp73)))

private theorem fact2848 : ¬(TopologyByExample.UltraconnectedSpace (sp73)) :=
  propLogic13 _ _ Shared00.fact285 («conditional_rule.closed-extension-ultraconnected» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2849 : ¬(NormalSpace (sp73)) :=
  propLogic8 _ _ _ fact2847 fact2848 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2850 : ¬(NormalSpace (sp66)) :=
  propLogic97 _ _ _ fact2849 («conditional_rule.sum-normal» (X := (Bool)) (Y := (sp73)))

private theorem fact2851 : ¬(TopologyByExample.HereditarilyConnectedSpace Bool) :=
  propLogic0 _ _ Shared00.fact279 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-hyperconnected» (X := (Bool)))

private theorem fact2852 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp73)) :=
  propLogic13 _ _ fact2851 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic2 _ _ _ fact2846 fact2852 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic97 _ _ _ fact2853 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : ¬(PerfectlyNormalSpace (sp73)) :=
  have _h5997 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic97 _ _ _ fact2855 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y := (sp73)))

private theorem fact2857 : ExtremallyDisconnected (sp73) :=
  propLogic3 _ _ fact2846 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X := (sp73)))

private theorem fact2858 : ExtremallyDisconnected (sp66) :=
  propLogic138 _ _ _ Shared00.fact278 fact2857 («conditional_rule.sum-extremally-disconnected» (X
    := (Bool)) (Y := (sp73)))

private theorem fact2859 : ¬(PreirreducibleSpace (sp66)) :=
  propLogic169 _ _ _ Shared00.fact279 («conditional_rule.sum-hyperconnected-summands» (X := (Bool))
    (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : ¬(PreconnectedSpace (sp66)) :=
  propLogic12 _ _ _ fact2858 fact2859 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : TopologyByExample.ScatteredSpace (sp73) :=
  propLogic14 _ _ Shared01.fact859 («conditional_rule.closed-extension-scattered» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : TopologyByExample.ScatteredSpace (sp66) :=
  propLogic138 _ _ _ Shared01.fact859 fact2861 («conditional_rule.sum-scattered» (X := (Bool)) (Y
    := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  propLogic169 _ _ _ Shared00.fact80 («conditional_rule.sum-strongly-connected-summands» (X :=
    (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  propLogic8 _ _ _ fact2862 fact2863 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact2864 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : LocallyPathConnectedSpace (sp73) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : LocallyConnectedSpace (sp73) :=
  propLogic3 _ _ fact2866 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : LocallyConnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact281 fact2867 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : LocallyPathConnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact282 fact2866 («conditional_rule.sum-locally-path-connected» (X :=
    (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  have _h6028 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic97 _ _ _ fact2870 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2872 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic8 _ _ _ fact2868 fact2863 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic8 _ _ _ fact2868 fact2863 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic1 _ _ fact2834 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic97 _ _ _ fact2874 («conditional_rule.sum-totally-path-disconnected» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2876 : ¬(TotallyDisconnectedSpace (sp73)) :=
  have _h6041 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2877 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic97 _ _ _ fact2876 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2878 : ¬(TotallySeparatedSpace (sp73)) :=
  have _h6046 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2879 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic97 _ _ _ fact2878 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2880 : ¬(ZeroDimensionalSpace (sp73)) :=
  have _h6051 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2881 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic97 _ _ _ fact2880 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2882 : ¬(DiscreteTopology (sp73)) :=
  propLogic0 _ _ fact2880 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2883 : ¬(DiscreteTopology (sp66)) :=
  propLogic97 _ _ _ fact2882 («conditional_rule.sum-discrete» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2884 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic0 _ _ fact2836 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2885 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic97 _ _ _ fact2884 («conditional_rule.sum-metrizable» (X := (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2886 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic0 _ _ fact2884 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2887 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic97 _ _ _ fact2886 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (sp73)))

private theorem fact2888 : CountablyCompactSpace Bool :=
  propLogic4 _ _ Shared01.fact842 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X
    := (Bool)))

private theorem fact2889 : CountablyCompactSpace (sp73) :=
  propLogic14 _ _ fact2888 («conditional_rule.closed-extension-countably-compact» (X := (Bool)))

private theorem fact2890 : TopologyByExample.CountablyParacompactSpace (sp73) :=
  propLogic4 _ _ fact2889 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2891 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic3 _ _ fact2890 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2892 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact277 fact2891 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2893 : CompactSpace (sp73) :=
  propLogic14 _ _ Shared01.fact842 («conditional_rule.closed-extension-compact» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2894 : CompactSpace (sp66) :=
  propLogic138 _ _ _ Shared01.fact842 fact2893 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2895 : ParacompactSpace (sp73) :=
  propLogic4 _ _ fact2893 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2896 : ParacompactSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact284 fact2895 («conditional_rule.sum-paracompact» (X := (Bool)) (Y
    := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2897 : TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionTailOnePointNat :=
  propLogic3 _ _ fact2060 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.DispersionTailOnePointNat)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2898 : TopologyByExample.PathPreconnectedSpace (sp73) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2899 : PreconnectedSpace (sp73) :=
  propLogic3 _ _ fact2898 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2900 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  have _h6091 : Nonempty Bool := condition582
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2901 : TopologyByExample.HasDispersionPoint (sp73) :=
  propLogic64 _ _ Shared01.fact867 («conditional_rule.closed-extension-dispersion-point» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2902 : TopologyByExample.BiconnectedSpace (sp73) :=
  propLogic3 _ _ fact2901 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2903 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic86 _ _ _ _ Shared00.fact289 Shared00.fact300 Shared00.fact312 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2904 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact2903 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2905 : ¬(TopologyByExample.BiconnectedSpace Bool) :=
  propLogic0 _ _ Shared01.fact846 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2906 : ¬(TopologyByExample.HasDispersionPoint Bool) :=
  propLogic1 _ _ fact2905 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (Bool)))

private theorem fact2907 : TopologyByExample.RigidSpace Empty :=
    TopologyByExample.PolishSpaces.rigid_of_isEmpty

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2908 : T0Space Empty :=
  propLogic4 _ _ fact2907 (fun _ ↦ «conditional_rule.rigid-implies-t0» (X := (Empty)))

private theorem fact2909 : TopologyByExample.CWComplexSpace Empty :=
    TopologyByExample.empty_cwComplexSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2910 : T2Space Empty :=
  propLogic4 _ _ fact2909 (fun _ ↦ «conditional_rule.cw-complex-implies-t2» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2911 : T1Space Empty :=
  propLogic3 _ _ fact2910 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (Empty)))

private theorem fact2912 : TopologyByExample.EmbeddableInRealLine Empty :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty

private theorem fact2913 : TopologyByExample.NowhereLocallyCompactSpace Empty :=
    TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2914 : ZeroDimensionalSpace Empty :=
  propLogic41 _ _ _ fact2912 fact2913 (fun _ _ ↦
    «conditional_rule.embeddable-in-real-line-nowhere-locally-compact-implies-zero-dimensional» (X
    := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2915 : TotallySeparatedSpace Empty :=
  propLogic42 _ _ _ fact2914 fact2908 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2916 : T25Space Empty :=
  propLogic4 _ _ fact2915 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2917 : TopologyByExample.FunctionallyHausdorffSpace Empty :=
  propLogic3 _ _ fact2915 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2918 : CompletelyRegularSpace Empty :=
  propLogic3 _ _ fact2914 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2919 : RegularSpace Empty :=
  propLogic4 _ _ fact2918 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (Empty)))

private theorem fact2920 : Subsingleton Empty := inferInstance

private theorem fact2921 : IndiscreteTopology Empty :=
  propLogic3 _ _ fact2920 (fun _ ↦ «conditional_rule.subsingleton-implies-indiscrete» (X :=
    (Empty)))

private theorem fact2922 : TopologyByExample.UltraconnectedSpace Empty :=
  propLogic4 _ _ fact2921 (fun _ ↦ «conditional_rule.indiscrete-implies-ultraconnected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2923 : NormalSpace Empty :=
  propLogic3 _ _ fact2922 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2924 : LocallyConnectedSpace Empty :=
  propLogic4 _ _ fact2909 (fun _ ↦ «conditional_rule.cw-complex-implies-locally-connected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2925 : PerfectlyNormalSpace Empty :=
  propLogic6 _ _ _ fact2924 fact2914 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2926 : CompletelyNormalSpace Empty :=
  propLogic3 _ _ fact2925 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2927 : TopologyByExample.BiconnectedSpace Empty :=
  propLogic3 _ _ fact2920 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2928 : PreconnectedSpace Empty :=
  propLogic4 _ _ fact2927 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2929 : TopologyByExample.ArcConnectedSpace Empty :=
  propLogic3 _ _ fact2920 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2930 : TopologyByExample.PathPreconnectedSpace Empty :=
  propLogic4 _ _ fact2929 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2931 : LocallyPathConnectedSpace Empty :=
  propLogic4 _ _ fact2909 (fun _ ↦ «conditional_rule.cw-complex-implies-locally-path-connected» (X
    := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2932 : DiscreteTopology Empty :=
  propLogic3 _ _ fact2920 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2933 : TopologyByExample.LocallyArcConnectedSpace Empty :=
  propLogic4 _ _ fact2932 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2934 : ¬(TopologyByExample.HasDispersionPoint Empty) :=
    TopologyByExample.not_hasDispersionPoint_of_isEmpty

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2935 : TopologyByExample.StronglyConnectedSpace Empty :=
  propLogic41 _ _ _ fact2927 fact2924 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (Empty)))

private theorem fact2936 : TopologyByExample.PunctiformSpace Empty :=
    TopologyByExample.PolishSpaces.punctiform_of_isEmpty

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2937 : TopologyByExample.TotallyPathDisconnectedSpace Empty :=
  propLogic4 _ _ fact2936 (fun _ ↦ «conditional_rule.punctiform-implies-totally-path-disconnected»
    (X := (Empty)))

private theorem fact2938 : TopologyByExample.HomogeneousSpace Empty :=
    TopologyByExample.PolishSpaces.homogeneous_of_isEmpty

private theorem fact2939 : ¬(TopologyByExample.AdmitsTopologicalGroupStructure Empty) :=
    TopologyByExample.PolishSpaces.empty_not_admitsTopologicalGroupStructure

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2940 : TotallyDisconnectedSpace Empty :=
  propLogic230 _ _ _ _ fact2912 fact2938 fact2939 (fun _ _ h3 ↦
    «conditional_rule.embeddable-in-real-line-homogeneous-not-td-implies-group» (X := (Empty)) (h3
    := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2941 : TopologyByExample.ScatteredSpace Empty :=
  propLogic4 _ _ fact2932 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2942 : TopologicalSpace.MetrizableSpace Empty :=
  propLogic4 _ _ fact2932 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2943 : TopologicalSpace.IsCompletelyMetrizableSpace Empty :=
  propLogic3 _ _ fact2932 (fun _ ↦ «conditional_rule.discrete-implies-completely-metrizable» (X :=
    (Empty)))

private theorem fact2944 : TopologyByExample.CountablyParacompactSpace Empty :=
  propLogic3 _ _ fact2925 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2945 : TopologyByExample.CountablyMetacompactSpace Empty :=
  propLogic3 _ _ fact2944 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (Empty)))

private theorem fact2946 : Finite Empty :=
  propLogic3 _ _ fact2920 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2947 : CompactSpace Empty :=
  propLogic3 _ _ fact2946 (fun _ ↦ «conditional_rule.finite-implies-compact» (X := (Empty)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2948 : ParacompactSpace Empty :=
  propLogic6 _ _ _ fact2924 fact2914 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X := (Empty)))
-- 110000000011000000000000000000: wedge(warsaw-circle, everywhere-doubled-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness40 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)))) := ⟨fact4, fact5, fact9, fact11, fact13, fact16,
    fact18, fact22, fact24, fact28, fact30, fact31, fact32, fact33, fact34, fact35, fact39, fact40,
    fact43, fact38, fact45, fact47, fact51, fact53, fact55, fact57, fact59, fact60, fact63, fact65⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises40 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.EverywhereDoubledLine)) = (fun i ↦ (3075 :
    Nat).testBit i.val) :=
  Core.mk_realises 3075 (dec_true fact4) (dec_true fact5) (dec_false fact9) (dec_false fact11)
    (dec_false fact13) (dec_false fact16) (dec_false fact18) (dec_false fact22) (dec_false fact24)
    (dec_false fact28) (dec_true fact30) (dec_true fact31) (dec_false fact32) (dec_false fact33)
    (dec_false fact34) (dec_false fact35) (dec_false fact39) (dec_false fact40) (dec_false fact43)
    (dec_false fact38) (dec_false fact45) (dec_false fact47) (dec_false fact51) (dec_false fact53)
    (dec_false fact55) (dec_false fact57) (dec_false fact59) (dec_false fact60) (dec_false fact63)
    (dec_false fact65)

/-- Existence of the indicated topological profile. -/
theorem existsRow40 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3075 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.EverywhereDoubledLine)), inferInstance, realises40⟩
-- 100000000011100000000000000000: uniform-cone(dispersion-tail-solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness50 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(T2Space (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered))))
    ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)))) := ⟨fact68, fact77, fact79, fact81,
    fact83, fact86, fact89, fact92, fact94, fact98, fact100, fact99, fact101, fact103, fact105,
    fact106, fact108, fact109, fact110, fact111, fact112, fact113, fact114, fact115, fact118,
    fact117, fact120, fact121, fact124, fact126⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises50 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailSolomonScattered)) = (fun i ↦ (7169 : Nat).testBit i.val) :=
  Core.mk_realises 7169 (dec_true fact68) (dec_false fact77) (dec_false fact79) (dec_false fact81)
    (dec_false fact83) (dec_false fact86) (dec_false fact89) (dec_false fact92) (dec_false fact94)
    (dec_false fact98) (dec_true fact100) (dec_true fact99) (dec_true fact101) (dec_false fact103)
    (dec_false fact105) (dec_false fact106) (dec_false fact108) (dec_false fact109) (dec_false
    fact110) (dec_false fact111) (dec_false fact112) (dec_false fact113) (dec_false fact114)
    (dec_false fact115) (dec_false fact118) (dec_false fact117) (dec_false fact120) (dec_false
    fact121) (dec_false fact124) (dec_false fact126)

/-- Existence of the indicated topological profile. -/
theorem existsRow50 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7169 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.DispersionTailSolomonScattered)),
    inferInstance, realises50⟩
-- 000001111011100000000000000000: wedge( balogh-arc-space, wedge( indiscrete-loop-blowup(
--   long-circle), uniform-cone( sum( double-arrow, pseudo-arc))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness66 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) := ⟨fact130, fact132, fact134, fact136,
    fact138, fact148, fact154, fact162, fact174, fact175, fact179, fact181, fact184, fact193,
    fact195, fact197, fact202, fact203, fact204, fact205, fact206, fact207, fact208, fact209,
    fact210, fact211, fact212, fact213, fact214, fact215⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises66 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))) = (fun i ↦ (7648 : Nat).testBit i.val) :=
  Core.mk_realises 7648 (dec_false fact130) (dec_false fact132) (dec_false fact134) (dec_false
    fact136) (dec_false fact138) (dec_true fact148) (dec_true fact154) (dec_true fact162) (dec_true
    fact174) (dec_false fact175) (dec_true fact179) (dec_true fact181) (dec_true fact184)
    (dec_false fact193) (dec_false fact195) (dec_false fact197) (dec_false fact202) (dec_false
    fact203) (dec_false fact204) (dec_false fact205) (dec_false fact206) (dec_false fact207)
    (dec_false fact208) (dec_false fact209) (dec_false fact210) (dec_false fact211) (dec_false
    fact212) (dec_false fact213) (dec_false fact214) (dec_false fact215)

/-- Existence of the indicated topological profile. -/
theorem existsRow66 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7648 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))), inferInstance, realises66⟩
-- 111111111011100000000000000000: wedge( balogh-arc-space, wedge( long-circle, uniform-cone( sum(
--   double-arrow, pseudo-arc))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness67 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))))) := ⟨fact221, fact225, fact229, fact234,
    fact239, fact241, fact243, fact245, fact247, fact248, fact250, fact252, fact254, fact256,
    fact258, fact260, fact268, fact269, fact270, fact271, fact272, fact273, fact274, fact275,
    fact276, fact277, fact278, fact279, fact280, fact281⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises67 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))))) = (fun i ↦ (7679 : Nat).testBit i.val) :=
  Core.mk_realises 7679 (dec_true fact221) (dec_true fact225) (dec_true fact229) (dec_true fact234)
    (dec_true fact239) (dec_true fact241) (dec_true fact243) (dec_true fact245) (dec_true fact247)
    (dec_false fact248) (dec_true fact250) (dec_true fact252) (dec_true fact254) (dec_false
    fact256) (dec_false fact258) (dec_false fact260) (dec_false fact268) (dec_false fact269)
    (dec_false fact270) (dec_false fact271) (dec_false fact272) (dec_false fact273) (dec_false
    fact274) (dec_false fact275) (dec_false fact276) (dec_false fact277) (dec_false fact278)
    (dec_false fact279) (dec_false fact280) (dec_false fact281)

/-- Existence of the indicated topological profile. -/
theorem existsRow67 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7679 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone ((TopologyByExample.DoubleArrow) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))))), inferInstance, realises67⟩
-- 110000000011010000000000000000: wedge(long-circle, everywhere-doubled-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness108 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)))) := ⟨fact282, fact283, fact284, fact285, fact286,
    fact287, fact288, fact289, fact290, fact291, fact292, fact293, fact294, fact297, fact298,
    fact299, fact302, fact303, fact304, fact305, fact306, fact307, fact308, fact309, fact310,
    fact311, fact312, fact313, fact314, fact315⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises108 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.EverywhereDoubledLine)) = (fun i ↦ (11267 :
    Nat).testBit i.val) :=
  Core.mk_realises 11267 (dec_true fact282) (dec_true fact283) (dec_false fact284) (dec_false
    fact285) (dec_false fact286) (dec_false fact287) (dec_false fact288) (dec_false fact289)
    (dec_false fact290) (dec_false fact291) (dec_true fact292) (dec_true fact293) (dec_false
    fact294) (dec_true fact297) (dec_false fact298) (dec_false fact299) (dec_false fact302)
    (dec_false fact303) (dec_false fact304) (dec_false fact305) (dec_false fact306) (dec_false
    fact307) (dec_false fact308) (dec_false fact309) (dec_false fact310) (dec_false fact311)
    (dec_false fact312) (dec_false fact313) (dec_false fact314) (dec_false fact315)

/-- Existence of the indicated topological profile. -/
theorem existsRow108 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11267
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.EverywhereDoubledLine)), inferInstance, realises108⟩
-- 110000000011011000000000000000: wedge(hewitt-star-doubled-circle, everywhere-doubled-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness149 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)))) := ⟨fact316, fact317, fact318, fact319, fact320,
    fact321, fact322, fact323, fact324, fact325, fact326, fact327, fact328, fact329, fact330,
    fact331, fact333, fact334, fact335, fact336, fact337, fact338, fact339, fact340, fact341,
    fact342, fact343, fact344, fact345, fact346⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises149 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.EverywhereDoubledLine)) = (fun i
    ↦ (27651 : Nat).testBit i.val) :=
  Core.mk_realises 27651 (dec_true fact316) (dec_true fact317) (dec_false fact318) (dec_false
    fact319) (dec_false fact320) (dec_false fact321) (dec_false fact322) (dec_false fact323)
    (dec_false fact324) (dec_false fact325) (dec_true fact326) (dec_true fact327) (dec_false
    fact328) (dec_true fact329) (dec_true fact330) (dec_false fact331) (dec_false fact333)
    (dec_false fact334) (dec_false fact335) (dec_false fact336) (dec_false fact337) (dec_false
    fact338) (dec_false fact339) (dec_false fact340) (dec_false fact341) (dec_false fact342)
    (dec_false fact343) (dec_false fact344) (dec_false fact345) (dec_false fact346)

/-- Existence of the indicated topological profile. -/
theorem existsRow149 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27651
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.EverywhereDoubledLine)), inferInstance, realises149⟩
-- 000000000011011100000000000000: wedge( open-extension( countable-power( interlocking-interval)),
--   everywhere-doubled-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness188 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (ℕ → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ
    → (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)))) :=
    ⟨fact347, fact348, fact349, fact350, fact351, fact352, fact353, fact354, fact355, fact356,
    fact357, fact358, fact359, fact360, fact361, fact362, fact363, fact365, fact364, fact366,
    fact367, fact368, fact369, fact370, fact371, fact372, fact373, fact374, fact375, fact376⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises188 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.EverywhereDoubledLine)) = (fun i ↦ (60416 : Nat).testBit i.val) :=
  Core.mk_realises 60416 (dec_false fact347) (dec_false fact348) (dec_false fact349) (dec_false
    fact350) (dec_false fact351) (dec_false fact352) (dec_false fact353) (dec_false fact354)
    (dec_false fact355) (dec_false fact356) (dec_true fact357) (dec_true fact358) (dec_false
    fact359) (dec_true fact360) (dec_true fact361) (dec_true fact362) (dec_false fact363)
    (dec_false fact365) (dec_false fact364) (dec_false fact366) (dec_false fact367) (dec_false
    fact368) (dec_false fact369) (dec_false fact370) (dec_false fact371) (dec_false fact372)
    (dec_false fact373) (dec_false fact374) (dec_false fact375) (dec_false fact376)

/-- Existence of the indicated topological profile. -/
theorem existsRow188 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (60416
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.EverywhereDoubledLine)),
    inferInstance, realises188⟩
-- 100000000011011100000000000000: wedge(overlapping-interval, everywhere-doubled-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness189 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)))) := ⟨fact377, fact378, fact379, fact380, fact381,
    fact382, fact383, fact384, fact385, fact386, fact387, fact388, fact389, fact390, fact391,
    fact392, fact394, fact395, fact393, fact396, fact397, fact398, fact399, fact400, fact401,
    fact402, fact403, fact404, fact405, fact406⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises189 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.EverywhereDoubledLine)) = (fun i ↦
    (60417 : Nat).testBit i.val) :=
  Core.mk_realises 60417 (dec_true fact377) (dec_false fact378) (dec_false fact379) (dec_false
    fact380) (dec_false fact381) (dec_false fact382) (dec_false fact383) (dec_false fact384)
    (dec_false fact385) (dec_false fact386) (dec_true fact387) (dec_true fact388) (dec_false
    fact389) (dec_true fact390) (dec_true fact391) (dec_true fact392) (dec_false fact394)
    (dec_false fact395) (dec_false fact393) (dec_false fact396) (dec_false fact397) (dec_false
    fact398) (dec_false fact399) (dec_false fact400) (dec_false fact401) (dec_false fact402)
    (dec_false fact403) (dec_false fact404) (dec_false fact405) (dec_false fact406)

/-- Existence of the indicated topological profile. -/
theorem existsRow189 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (60417
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.EverywhereDoubledLine)), inferInstance, realises189⟩
-- 110000000011011100000000000000: everywhere-doubled-line

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness190 : (T0Space TopologyByExample.EverywhereDoubledLine) ∧ (T1Space
    TopologyByExample.EverywhereDoubledLine) ∧ (¬(T2Space TopologyByExample.EverywhereDoubledLine))
    ∧ (¬(T25Space TopologyByExample.EverywhereDoubledLine)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.EverywhereDoubledLine)) ∧
    (¬(RegularSpace TopologyByExample.EverywhereDoubledLine)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(NormalSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (PreconnectedSpace
    TopologyByExample.EverywhereDoubledLine) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.EverywhereDoubledLine) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (LocallyConnectedSpace
    TopologyByExample.EverywhereDoubledLine) ∧ (LocallyPathConnectedSpace
    TopologyByExample.EverywhereDoubledLine) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.EverywhereDoubledLine) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(DiscreteTopology
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(CompactSpace
    TopologyByExample.EverywhereDoubledLine)) ∧ (¬(ParacompactSpace
    TopologyByExample.EverywhereDoubledLine)) := ⟨fact3, fact0, fact8, fact10, fact12, fact15,
    fact17, fact21, fact23, fact27, fact29, fact6, fact7, fact296, fact295, fact48, fact300,
    fact301, fact42, fact37, fact44, fact46, fact50, fact52, fact54, fact56, fact58, fact25,
    fact62, fact64⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises190 : Core.studyRow (TopologyByExample.EverywhereDoubledLine) = (fun i ↦ (60419 :
    Nat).testBit i.val) :=
  Core.mk_realises 60419 (dec_true fact3) (dec_true fact0) (dec_false fact8) (dec_false fact10)
    (dec_false fact12) (dec_false fact15) (dec_false fact17) (dec_false fact21) (dec_false fact23)
    (dec_false fact27) (dec_true fact29) (dec_true fact6) (dec_false fact7) (dec_true fact296)
    (dec_true fact295) (dec_true fact48) (dec_false fact300) (dec_false fact301) (dec_false fact42)
    (dec_false fact37) (dec_false fact44) (dec_false fact46) (dec_false fact50) (dec_false fact52)
    (dec_false fact54) (dec_false fact56) (dec_false fact58) (dec_false fact25) (dec_false fact62)
    (dec_false fact64)

/-- Existence of the indicated topological profile. -/
theorem existsRow190 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (60419
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.EverywhereDoubledLine), inferInstance, realises190⟩
-- 110000000010000000100000000000: wedge(dispersion-cantor-chain, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness215 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact407, fact408, fact409, fact410, fact411,
    fact412, fact413, fact414, fact415, fact416, fact417, fact418, fact419, fact420, fact421,
    fact422, fact424, fact425, fact426, fact427, fact428, fact429, fact430, fact431, fact432,
    fact433, fact434, fact435, fact436, fact437⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises215 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittCondensedRudinArc)) = (fun i
    ↦ (263171 : Nat).testBit i.val) :=
  Core.mk_realises 263171 (dec_true fact407) (dec_true fact408) (dec_false fact409) (dec_false
    fact410) (dec_false fact411) (dec_false fact412) (dec_false fact413) (dec_false fact414)
    (dec_false fact415) (dec_false fact416) (dec_true fact417) (dec_false fact418) (dec_false
    fact419) (dec_false fact420) (dec_false fact421) (dec_false fact422) (dec_false fact424)
    (dec_false fact425) (dec_true fact426) (dec_false fact427) (dec_false fact428) (dec_false
    fact429) (dec_false fact430) (dec_false fact431) (dec_false fact432) (dec_false fact433)
    (dec_false fact434) (dec_false fact435) (dec_false fact436) (dec_false fact437)

/-- Existence of the indicated topological profile. -/
theorem existsRow215 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263171
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises215⟩
-- 000000010011010000100000000000: product(gao-space, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness250 : (¬(T0Space ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (NormalSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology
    Bool ⊤)))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Gao.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)))) := ⟨fact440, fact441, fact442,
    fact443, fact444, fact445, fact446, fact447, fact448, fact449, fact450, fact451, fact455,
    fact456, fact457, fact458, fact459, fact460, fact461, fact462, fact463, fact464, fact465,
    fact466, fact453, fact467, fact468, fact469, fact470, fact471⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises250 : Core.studyRow ((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)) = (fun
    i ↦ (273536 : Nat).testBit i.val) :=
  Core.mk_realises 273536 (dec_false fact440) (dec_false fact441) (dec_false fact442) (dec_false
    fact443) (dec_false fact444) (dec_false fact445) (dec_false fact446) (dec_true fact447)
    (dec_false fact448) (dec_false fact449) (dec_true fact450) (dec_true fact451) (dec_false
    fact455) (dec_true fact456) (dec_false fact457) (dec_false fact458) (dec_false fact459)
    (dec_false fact460) (dec_true fact461) (dec_false fact462) (dec_false fact463) (dec_false
    fact464) (dec_false fact465) (dec_false fact466) (dec_false fact453) (dec_false fact467)
    (dec_false fact468) (dec_false fact469) (dec_false fact470) (dec_false fact471)

/-- Existence of the indicated topological profile. -/
theorem existsRow250 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273536
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (WithTopology Bool ⊤)), inferInstance, realises250⟩
-- 100000010011010000100000000000: gao-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness251 : (T0Space TopologyByExample.Gao.Space) ∧ (¬(T1Space
    TopologyByExample.Gao.Space)) ∧ (¬(T2Space TopologyByExample.Gao.Space)) ∧ (¬(T25Space
    TopologyByExample.Gao.Space)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Gao.Space)) ∧ (¬(RegularSpace TopologyByExample.Gao.Space)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.Gao.Space)) ∧ (NormalSpace
    TopologyByExample.Gao.Space) ∧ (¬(CompletelyNormalSpace TopologyByExample.Gao.Space)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Gao.Space)) ∧ (PreconnectedSpace
    TopologyByExample.Gao.Space) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Gao.Space) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Gao.Space)) ∧ (LocallyConnectedSpace TopologyByExample.Gao.Space) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.Gao.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Gao.Space)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Gao.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Gao.Space)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.Gao.Space) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Gao.Space)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Gao.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Gao.Space)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Gao.Space)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.Gao.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.Gao.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Gao.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Gao.Space)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Gao.Space)) ∧ (¬(CompactSpace TopologyByExample.Gao.Space)) ∧
    (¬(ParacompactSpace TopologyByExample.Gao.Space)) := ⟨Shared02.fact317, Shared02.fact318,
    Shared02.fact308, Shared02.fact322, Shared02.fact304, Shared02.fact315, Shared02.fact296,
    Shared02.fact310, Shared02.fact293, Shared02.fact312, Shared02.fact299, Shared02.fact298,
    fact472, Shared02.fact289, Shared02.fact290, Shared02.fact305, Shared02.fact283, fact473,
    Shared02.fact294, Shared02.fact320, Shared02.fact319, Shared02.fact321, Shared02.fact323,
    Shared02.fact316, Shared02.fact302, Shared02.fact309, Shared02.fact291, Shared02.fact284,
    Shared02.fact287, Shared02.fact311⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises251 : Core.studyRow (TopologyByExample.Gao.Space) = (fun i ↦ (273537 :
    Nat).testBit i.val) :=
  Core.mk_realises 273537 (dec_true Shared02.fact317) (dec_false Shared02.fact318) (dec_false
    Shared02.fact308) (dec_false Shared02.fact322) (dec_false Shared02.fact304) (dec_false
    Shared02.fact315) (dec_false Shared02.fact296) (dec_true Shared02.fact310) (dec_false
    Shared02.fact293) (dec_false Shared02.fact312) (dec_true Shared02.fact299) (dec_true
    Shared02.fact298) (dec_false fact472) (dec_true Shared02.fact289) (dec_false Shared02.fact290)
    (dec_false Shared02.fact305) (dec_false Shared02.fact283) (dec_false fact473) (dec_true
    Shared02.fact294) (dec_false Shared02.fact320) (dec_false Shared02.fact319) (dec_false
    Shared02.fact321) (dec_false Shared02.fact323) (dec_false Shared02.fact316) (dec_false
    Shared02.fact302) (dec_false Shared02.fact309) (dec_false Shared02.fact291) (dec_false
    Shared02.fact284) (dec_false Shared02.fact287) (dec_false Shared02.fact311)

/-- Existence of the indicated topological profile. -/
theorem existsRow251 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273537
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Gao.Space), inferInstance, realises251⟩
-- 100000000011110000100000000000: product(cofinite-reals, gao-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness255 : (T0Space ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space))) ∧ (¬(T1Space
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(T2Space ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(RegularSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(NormalSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (PreconnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space))) ∧ (TopologyByExample.PathPreconnectedSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.Gao.Space))) ∧ (TopologyByExample.ArcConnectedSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.Gao.Space))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.Gao.Space))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(TotallySeparatedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(DiscreteTopology
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(CompactSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.Gao.Space)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.Gao.Space)))) := ⟨fact474, fact476, fact477, fact478, fact479, fact480,
    fact481, fact482, fact483, fact484, fact485, fact486, fact487, fact488, fact489, fact490,
    fact491, fact492, fact493, fact494, fact495, fact496, fact497, fact498, fact499, fact500,
    fact501, fact502, fact503, fact504⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises255 : Core.studyRow ((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)) = (fun
    i ↦ (277505 : Nat).testBit i.val) :=
  Core.mk_realises 277505 (dec_true fact474) (dec_false fact476) (dec_false fact477) (dec_false
    fact478) (dec_false fact479) (dec_false fact480) (dec_false fact481) (dec_false fact482)
    (dec_false fact483) (dec_false fact484) (dec_true fact485) (dec_true fact486) (dec_true
    fact487) (dec_true fact488) (dec_false fact489) (dec_false fact490) (dec_false fact491)
    (dec_false fact492) (dec_true fact493) (dec_false fact494) (dec_false fact495) (dec_false
    fact496) (dec_false fact497) (dec_false fact498) (dec_false fact499) (dec_false fact500)
    (dec_false fact501) (dec_false fact502) (dec_false fact503) (dec_false fact504)

/-- Existence of the indicated topological profile. -/
theorem existsRow255 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277505
    : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (TopologyByExample.Gao.Space)), inferInstance, realises255⟩
-- 100000010011011000100000000000: closed-extension(gao-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness270 : (T0Space (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)))) := ⟨fact505, fact506,
    fact507, fact508, fact509, fact510, fact511, fact513, fact516, fact517, fact519, fact518,
    fact520, fact522, fact521, fact523, fact524, fact525, fact526, fact527, fact528, fact529,
    fact530, fact531, fact532, fact533, fact535, fact537, fact538, fact540⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises270 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.Gao.Space)) = (fun i ↦ (289921 : Nat).testBit i.val) :=
  Core.mk_realises 289921 (dec_true fact505) (dec_false fact506) (dec_false fact507) (dec_false
    fact508) (dec_false fact509) (dec_false fact510) (dec_false fact511) (dec_true fact513)
    (dec_false fact516) (dec_false fact517) (dec_true fact519) (dec_true fact518) (dec_false
    fact520) (dec_true fact522) (dec_true fact521) (dec_false fact523) (dec_false fact524)
    (dec_false fact525) (dec_true fact526) (dec_false fact527) (dec_false fact528) (dec_false
    fact529) (dec_false fact530) (dec_false fact531) (dec_false fact532) (dec_false fact533)
    (dec_false fact535) (dec_false fact537) (dec_false fact538) (dec_false fact540)

/-- Existence of the indicated topological profile. -/
theorem existsRow270 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289921
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.Gao.Space)), inferInstance, realises270⟩
-- 111111100000010000010000000000: wedge(finite-discrete, pathless-cone(rudin-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness321 : (T0Space (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (Bool) (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (Bool) (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) := ⟨fact541, fact542, fact543, fact544, fact545,
    fact546, fact547, fact548, fact549, fact550, fact551, fact552, fact554, fact555, fact556,
    fact557, fact558, fact559, fact560, fact561, fact562, fact563, fact564, fact565, fact566,
    fact567, fact568, fact569, fact570, fact571⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises321 : Core.studyRow (TopologyByExample.ClosedPointWedge (Bool)
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) = (fun i ↦ (532607 :
    Nat).testBit i.val) :=
  Core.mk_realises 532607 (dec_true fact541) (dec_true fact542) (dec_true fact543) (dec_true
    fact544) (dec_true fact545) (dec_true fact546) (dec_true fact547) (dec_false fact548)
    (dec_false fact549) (dec_false fact550) (dec_false fact551) (dec_false fact552) (dec_false
    fact554) (dec_true fact555) (dec_false fact556) (dec_false fact557) (dec_false fact558)
    (dec_false fact559) (dec_false fact560) (dec_true fact561) (dec_false fact562) (dec_false
    fact563) (dec_false fact564) (dec_false fact565) (dec_false fact566) (dec_false fact567)
    (dec_false fact568) (dec_false fact569) (dec_false fact570) (dec_false fact571)

/-- Existence of the indicated topological profile. -/
theorem existsRow321 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532607
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Bool) (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))), inferInstance, realises321⟩
-- 111111110000010000010000000000: sum(finite-discrete, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness322 : (T0Space ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T25Space ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace))) ∧ (RegularSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (NormalSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Bool)
    ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact572, fact573, fact574, fact575, fact576,
    fact577, fact578, fact579, fact580, fact581, fact584, fact585, fact586, fact587, fact588,
    fact589, fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598,
    fact599, fact600, fact601, fact602, fact603⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises322 : Core.studyRow ((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦
    (532735 : Nat).testBit i.val) :=
  Core.mk_realises 532735 (dec_true fact572) (dec_true fact573) (dec_true fact574) (dec_true
    fact575) (dec_true fact576) (dec_true fact577) (dec_true fact578) (dec_true fact579) (dec_false
    fact580) (dec_false fact581) (dec_false fact584) (dec_false fact585) (dec_false fact586)
    (dec_true fact587) (dec_false fact588) (dec_false fact589) (dec_false fact590) (dec_false
    fact591) (dec_false fact592) (dec_true fact593) (dec_false fact594) (dec_false fact595)
    (dec_false fact596) (dec_false fact597) (dec_false fact598) (dec_false fact599) (dec_false
    fact600) (dec_false fact601) (dec_false fact602) (dec_false fact603)

/-- Existence of the indicated topological profile. -/
theorem existsRow322 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532735
    : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises322⟩
-- 110000000010000000110000000000: wedge(dispersion-cantor-chain, hewitt-tpd-rudin-bernstein)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness351 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)))) := ⟨fact604, fact605, fact606, fact607,
    fact608, fact609, fact610, fact611, fact612, fact613, fact614, fact615, fact616, fact617,
    fact618, fact619, fact620, fact621, fact622, fact623, fact624, fact625, fact626, fact627,
    fact628, fact629, fact630, fact631, fact632, fact633⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises351 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.HewittTPDRudinBernstein.Space)) =
    (fun i ↦ (787459 : Nat).testBit i.val) :=
  Core.mk_realises 787459 (dec_true fact604) (dec_true fact605) (dec_false fact606) (dec_false
    fact607) (dec_false fact608) (dec_false fact609) (dec_false fact610) (dec_false fact611)
    (dec_false fact612) (dec_false fact613) (dec_true fact614) (dec_false fact615) (dec_false
    fact616) (dec_false fact617) (dec_false fact618) (dec_false fact619) (dec_false fact620)
    (dec_false fact621) (dec_true fact622) (dec_true fact623) (dec_false fact624) (dec_false
    fact625) (dec_false fact626) (dec_false fact627) (dec_false fact628) (dec_false fact629)
    (dec_false fact630) (dec_false fact631) (dec_false fact632) (dec_false fact633)

/-- Existence of the indicated topological profile. -/
theorem existsRow351 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (787459
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.HewittTPDRudinBernstein.Space)), inferInstance, realises351⟩
-- 111111100000000000011000000000: sum(erdos-norm-extension, naturals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness374 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension)
    ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧ (T2Space
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (RegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (¬(NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) := ⟨fact634, fact635, fact636, fact637, fact638,
    fact639, fact640, fact641, fact642, fact643, fact646, fact647, fact648, fact653, fact655,
    fact657, fact658, fact659, fact660, fact661, fact662, fact663, fact664, fact665, fact666,
    fact667, fact668, fact669, fact672, fact673⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises374 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.NaturalsContinuumPower)) = (fun i ↦ (1572991 : Nat).testBit i.val) :=
  Core.mk_realises 1572991 (dec_true fact634) (dec_true fact635) (dec_true fact636) (dec_true
    fact637) (dec_true fact638) (dec_true fact639) (dec_true fact640) (dec_false fact641)
    (dec_false fact642) (dec_false fact643) (dec_false fact646) (dec_false fact647) (dec_false
    fact648) (dec_false fact653) (dec_false fact655) (dec_false fact657) (dec_false fact658)
    (dec_false fact659) (dec_false fact660) (dec_true fact661) (dec_true fact662) (dec_false
    fact663) (dec_false fact664) (dec_false fact665) (dec_false fact666) (dec_false fact667)
    (dec_false fact668) (dec_false fact669) (dec_false fact672) (dec_false fact673)

/-- Existence of the indicated topological profile. -/
theorem existsRow374 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572991 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.NaturalsContinuumPower)),
    inferInstance, realises374⟩
-- 111111110000000000011000000000: sum(erdos-norm-extension, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness375 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (RegularSpace ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (NormalSpace ((TopologyByExample.ErdosNormExtension)
    ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)))) := ⟨fact674, fact675, fact676, fact677, fact678,
    fact679, fact680, fact681, fact682, fact683, fact685, fact686, fact687, fact688, fact689,
    fact690, fact691, fact692, fact693, fact694, fact695, fact696, fact697, fact698, fact699,
    fact700, fact701, fact702, fact703, fact704⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises375 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (1573119 : Nat).testBit i.val) :=
  Core.mk_realises 1573119 (dec_true fact674) (dec_true fact675) (dec_true fact676) (dec_true
    fact677) (dec_true fact678) (dec_true fact679) (dec_true fact680) (dec_true fact681) (dec_false
    fact682) (dec_false fact683) (dec_false fact685) (dec_false fact686) (dec_false fact687)
    (dec_false fact688) (dec_false fact689) (dec_false fact690) (dec_false fact691) (dec_false
    fact692) (dec_false fact693) (dec_true fact694) (dec_true fact695) (dec_false fact696)
    (dec_false fact697) (dec_false fact698) (dec_false fact699) (dec_false fact700) (dec_false
    fact701) (dec_false fact702) (dec_false fact703) (dec_false fact704)

/-- Existence of the indicated topological profile. -/
theorem existsRow375 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1573119 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises375⟩
-- 100000000010000000100001000000: wedge(khalimsky-line, dispersion-tail-solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness398 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)))) := ⟨fact706, fact707, fact708, fact709,
    fact710, fact711, fact712, fact713, fact714, fact715, fact716, fact717, fact718, fact719,
    fact720, fact722, fact724, fact725, fact726, fact728, fact731, fact733, fact735, fact736,
    fact737, fact738, fact739, fact740, fact741, fact742⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises398 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.DispersionTailSolomonScattered)) = (fun i
    ↦ (8651777 : Nat).testBit i.val) :=
  Core.mk_realises 8651777 (dec_true fact706) (dec_false fact707) (dec_false fact708) (dec_false
    fact709) (dec_false fact710) (dec_false fact711) (dec_false fact712) (dec_false fact713)
    (dec_false fact714) (dec_false fact715) (dec_true fact716) (dec_false fact717) (dec_false
    fact718) (dec_false fact719) (dec_false fact720) (dec_false fact722) (dec_false fact724)
    (dec_false fact725) (dec_true fact726) (dec_false fact728) (dec_false fact731) (dec_false
    fact733) (dec_false fact735) (dec_true fact736) (dec_false fact737) (dec_false fact738)
    (dec_false fact739) (dec_false fact740) (dec_false fact741) (dec_false fact742)

/-- Existence of the indicated topological profile. -/
theorem existsRow398 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8651777 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.DispersionTailSolomonScattered)), inferInstance, realises398⟩
-- 100000000010000011100001000000: dispersion-tail-solomon-scattered

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness408 : (T0Space TopologyByExample.DispersionTailSolomonScattered) ∧ (¬(T1Space
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(T2Space
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(T25Space
    TopologyByExample.DispersionTailSolomonScattered)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(RegularSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(NormalSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (PreconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.DispersionTailSolomonScattered) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.DispersionTailSolomonScattered) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.DispersionTailSolomonScattered) ∧ (¬(DiscreteTopology
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(CompactSpace
    TopologyByExample.DispersionTailSolomonScattered)) ∧ (¬(ParacompactSpace
    TopologyByExample.DispersionTailSolomonScattered)) := ⟨fact67, fact76, fact78, fact80, fact82,
    fact85, fact88, fact91, fact93, fact97, fact70, fact73, fact74, fact102, fact104, fact721,
    fact743, fact71, fact69, fact727, fact730, fact732, fact734, fact66, fact729, fact116, fact119,
    fact95, fact123, fact125⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises408 : Core.studyRow (TopologyByExample.DispersionTailSolomonScattered) = (fun i ↦
    (8848385 : Nat).testBit i.val) :=
  Core.mk_realises 8848385 (dec_true fact67) (dec_false fact76) (dec_false fact78) (dec_false
    fact80) (dec_false fact82) (dec_false fact85) (dec_false fact88) (dec_false fact91) (dec_false
    fact93) (dec_false fact97) (dec_true fact70) (dec_false fact73) (dec_false fact74) (dec_false
    fact102) (dec_false fact104) (dec_false fact721) (dec_true fact743) (dec_true fact71) (dec_true
    fact69) (dec_false fact727) (dec_false fact730) (dec_false fact732) (dec_false fact734)
    (dec_true fact66) (dec_false fact729) (dec_false fact116) (dec_false fact119) (dec_false
    fact95) (dec_false fact123) (dec_false fact125)

/-- Existence of the indicated topological profile. -/
theorem existsRow408 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8848385 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.DispersionTailSolomonScattered), inferInstance, realises408⟩
-- 111111000000000000011001000000: sum(mysior-space, double-solomon)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness415 : (T0Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (T1Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (T2Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (T25Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (RegularSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)))) := ⟨fact746, fact749, fact750, fact754,
    fact756, fact757, fact758, fact760, fact762, fact764, fact767, fact768, fact769, fact775,
    fact777, fact779, fact780, fact781, fact782, fact784, fact785, fact786, fact788, fact789,
    fact790, fact793, fact795, fact797, fact799, fact800⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises415 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.ScatteredDoubleSolomon.Space)) = (fun i ↦ (9961535 : Nat).testBit i.val) :=
  Core.mk_realises 9961535 (dec_true fact746) (dec_true fact749) (dec_true fact750) (dec_true
    fact754) (dec_true fact756) (dec_true fact757) (dec_false fact758) (dec_false fact760)
    (dec_false fact762) (dec_false fact764) (dec_false fact767) (dec_false fact768) (dec_false
    fact769) (dec_false fact775) (dec_false fact777) (dec_false fact779) (dec_false fact780)
    (dec_false fact781) (dec_false fact782) (dec_true fact784) (dec_true fact785) (dec_false
    fact786) (dec_false fact788) (dec_true fact789) (dec_false fact790) (dec_false fact793)
    (dec_false fact795) (dec_false fact797) (dec_false fact799) (dec_false fact800)

/-- Existence of the indicated topological profile. -/
theorem existsRow415 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961535 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.ScatteredDoubleSolomon.Space)), inferInstance,
    realises415⟩
-- 111111100000000000011001000000: double-solomon

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness416 : (T0Space TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (T1Space
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (T2Space
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (T25Space
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (RegularSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (CompletelyRegularSpace
    TopologyByExample.ScatteredDoubleSolomon.Space) ∧ (¬(NormalSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(PreconnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space)
    ∧ (TotallyDisconnectedSpace TopologyByExample.ScatteredDoubleSolomon.Space) ∧
    (¬(TotallySeparatedSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.ScatteredDoubleSolomon.Space) ∧
    (¬(DiscreteTopology TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.ScatteredDoubleSolomon.Space))
    ∧ (¬(CompactSpace TopologyByExample.ScatteredDoubleSolomon.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.ScatteredDoubleSolomon.Space)) := ⟨fact745, fact748, fact747, fact753,
    fact755, fact752, fact751, fact759, fact761, fact763, fact801, fact802, fact804, fact774,
    fact776, fact778, fact805, fact806, fact808, fact783, fact770, fact771, fact787, fact744,
    fact773, fact792, fact794, fact796, fact798, fact791⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises416 : Core.studyRow (TopologyByExample.ScatteredDoubleSolomon.Space) = (fun i ↦
    (9961599 : Nat).testBit i.val) :=
  Core.mk_realises 9961599 (dec_true fact745) (dec_true fact748) (dec_true fact747) (dec_true
    fact753) (dec_true fact755) (dec_true fact752) (dec_true fact751) (dec_false fact759)
    (dec_false fact761) (dec_false fact763) (dec_false fact801) (dec_false fact802) (dec_false
    fact804) (dec_false fact774) (dec_false fact776) (dec_false fact778) (dec_false fact805)
    (dec_false fact806) (dec_false fact808) (dec_true fact783) (dec_true fact770) (dec_false
    fact771) (dec_false fact787) (dec_true fact744) (dec_false fact773) (dec_false fact792)
    (dec_false fact794) (dec_false fact796) (dec_false fact798) (dec_false fact791)

/-- Existence of the indicated topological profile. -/
theorem existsRow416 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961599 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ScatteredDoubleSolomon.Space), inferInstance, realises416⟩
-- 100000000011100000000000000100: uniform-cone(dispersion-tail-nat)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness480 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)))) := ⟨fact811, fact820,
    fact822, fact824, fact827, fact830, fact833, fact836, fact838, fact840, fact842, fact841,
    fact843, fact845, fact847, fact848, fact850, fact851, fact852, fact853, fact854, fact855,
    fact856, fact857, fact861, fact860, fact863, fact865, fact867, fact868⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises480 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.DispersionTailNat)) = (fun i ↦ (134224897 : Nat).testBit i.val) :=
  Core.mk_realises 134224897 (dec_true fact811) (dec_false fact820) (dec_false fact822) (dec_false
    fact824) (dec_false fact827) (dec_false fact830) (dec_false fact833) (dec_false fact836)
    (dec_false fact838) (dec_false fact840) (dec_true fact842) (dec_true fact841) (dec_true
    fact843) (dec_false fact845) (dec_false fact847) (dec_false fact848) (dec_false fact850)
    (dec_false fact851) (dec_false fact852) (dec_false fact853) (dec_false fact854) (dec_false
    fact855) (dec_false fact856) (dec_false fact857) (dec_false fact861) (dec_false fact860)
    (dec_false fact863) (dec_true fact865) (dec_false fact867) (dec_false fact868)

/-- Existence of the indicated topological profile. -/
theorem existsRow480 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224897 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.DispersionTailNat)), inferInstance,
    realises480⟩
-- 000000011011100000000000000100: wedge( wedge( open-extension( countable-power(
--   double-pointed-reals)), long-line), warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness494 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)))) := ⟨fact869,
    fact872, fact877, fact880, fact890, fact897, fact900, fact901, fact902, fact904, fact905,
    fact906, fact907, fact908, fact909, fact910, fact912, fact914, fact911, fact915, fact916,
    fact917, fact918, fact919, fact920, fact922, fact924, fact928, fact930, fact932⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises494 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)) (TopologyByExample.WarsawCircle)) = (fun i ↦ (134225280
    : Nat).testBit i.val) :=
  Core.mk_realises 134225280 (dec_false fact869) (dec_false fact872) (dec_false fact877) (dec_false
    fact880) (dec_false fact890) (dec_false fact897) (dec_false fact900) (dec_true fact901)
    (dec_true fact902) (dec_false fact904) (dec_true fact905) (dec_true fact906) (dec_true fact907)
    (dec_false fact908) (dec_false fact909) (dec_false fact910) (dec_false fact912) (dec_false
    fact914) (dec_false fact911) (dec_false fact915) (dec_false fact916) (dec_false fact917)
    (dec_false fact918) (dec_false fact919) (dec_false fact920) (dec_false fact922) (dec_false
    fact924) (dec_true fact928) (dec_false fact930) (dec_false fact932)

/-- Existence of the indicated topological profile. -/
theorem existsRow494 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225280 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤))) (TopologyByExample.LongLine))
    (TopologyByExample.WarsawCircle)), inferInstance, realises494⟩
-- 110000000011110000000000000100: uniform-cone(uniform-cone(free-ultrafilter-topology))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness556 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))))) ∧ (T1Space
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ))))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ))))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ))))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))))) := ⟨fact936, fact938,
    fact942, fact945, fact948, fact951, fact959, fact965, fact968, fact974, fact976, fact975,
    fact977, fact980, fact985, fact986, fact988, fact989, fact990, fact992, fact997, fact998,
    fact999, fact1000, fact996, fact995, fact1003, fact1006, fact1008, fact1011⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises556 : Core.studyRow (TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) = (fun i ↦ (134233091 :
    Nat).testBit i.val) :=
  Core.mk_realises 134233091 (dec_true fact936) (dec_true fact938) (dec_false fact942) (dec_false
    fact945) (dec_false fact948) (dec_false fact951) (dec_false fact959) (dec_false fact965)
    (dec_false fact968) (dec_false fact974) (dec_true fact976) (dec_true fact975) (dec_true
    fact977) (dec_true fact980) (dec_false fact985) (dec_false fact986) (dec_false fact988)
    (dec_false fact989) (dec_false fact990) (dec_false fact992) (dec_false fact997) (dec_false
    fact998) (dec_false fact999) (dec_false fact1000) (dec_false fact996) (dec_false fact995)
    (dec_false fact1003) (dec_true fact1006) (dec_false fact1008) (dec_false fact1011)

/-- Existence of the indicated topological profile. -/
theorem existsRow556 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233091 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))), inferInstance, realises556⟩
-- 000001110000011100000000000100: product(unit-interval, sum(double-pointed-reals, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness624 : (¬(T0Space ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (RegularSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (NormalSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace ((unitInterval) × ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) × ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace ((unitInterval)
    × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) × ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ×
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ×
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace ((unitInterval) × ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology ((unitInterval) × ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((unitInterval)
    × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(ParacompactSpace ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) := ⟨fact1017, fact1019, fact1021, fact1023, fact1025,
    fact1027, fact1029, fact1033, fact1035, fact1036, fact1039, fact1041, fact1042, fact1044,
    fact1046, fact1048, fact1051, fact1052, fact1054, fact1056, fact1058, fact1060, fact1062,
    fact1064, fact1065, fact1067, fact1069, fact1071, fact1073, fact1075⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises624 : Core.studyRow ((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) = (fun i ↦ (134275296 : Nat).testBit i.val) :=
  Core.mk_realises 134275296 (dec_false fact1017) (dec_false fact1019) (dec_false fact1021)
    (dec_false fact1023) (dec_false fact1025) (dec_true fact1027) (dec_true fact1029) (dec_true
    fact1033) (dec_false fact1035) (dec_false fact1036) (dec_false fact1039) (dec_false fact1041)
    (dec_false fact1042) (dec_true fact1044) (dec_true fact1046) (dec_true fact1048) (dec_false
    fact1051) (dec_false fact1052) (dec_false fact1054) (dec_false fact1056) (dec_false fact1058)
    (dec_false fact1060) (dec_false fact1062) (dec_false fact1064) (dec_false fact1065) (dec_false
    fact1067) (dec_false fact1069) (dec_true fact1071) (dec_false fact1073) (dec_false fact1075)

/-- Existence of the indicated topological profile. -/
theorem existsRow624 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275296 : Nat).testBit i.val) :=
  ⟨((unitInterval) × ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))), inferInstance,
    realises624⟩
-- 000000011011111100000000000100: wedge(long-line, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness650 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) := ⟨fact1076, fact1077,
    fact1078, fact1079, fact1080, fact1081, fact1082, fact1083, fact1084, fact1085, fact1086,
    fact1087, fact1088, fact1089, fact1090, fact1091, fact1093, fact1094, fact1095, fact1096,
    fact1097, fact1098, fact1099, fact1100, fact1101, fact1102, fact1103, fact1104, fact1105,
    fact1106⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises650 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))) =
    (fun i ↦ (134282624 : Nat).testBit i.val) :=
  Core.mk_realises 134282624 (dec_false fact1076) (dec_false fact1077) (dec_false fact1078)
    (dec_false fact1079) (dec_false fact1080) (dec_false fact1081) (dec_false fact1082) (dec_true
    fact1083) (dec_true fact1084) (dec_false fact1085) (dec_true fact1086) (dec_true fact1087)
    (dec_true fact1088) (dec_true fact1089) (dec_true fact1090) (dec_true fact1091) (dec_false
    fact1093) (dec_false fact1094) (dec_false fact1095) (dec_false fact1096) (dec_false fact1097)
    (dec_false fact1098) (dec_false fact1099) (dec_false fact1100) (dec_false fact1101) (dec_false
    fact1102) (dec_false fact1103) (dec_true fact1104) (dec_false fact1105) (dec_false fact1106)

/-- Existence of the indicated topological profile. -/
theorem existsRow650 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282624 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises650⟩
-- 110000000010000000110000000100: wedge(kirch-space, dispersion-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness803 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.DispersionCantorChain))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.DispersionCantorChain)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.DispersionCantorChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)))) := ⟨fact1107, fact1108, fact1109, fact1110,
    fact1111, fact1112, fact1113, fact1114, fact1115, fact1116, fact1117, fact1118, fact1119,
    fact1120, fact1121, fact1122, fact1123, fact1124, fact1125, fact1126, fact1127, fact1128,
    fact1129, fact1130, fact1131, fact1132, fact1133, fact1135, fact1136, fact1137⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises803 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.DispersionCantorChain)) = (fun i ↦ (135005187
    : Nat).testBit i.val) :=
  Core.mk_realises 135005187 (dec_true fact1107) (dec_true fact1108) (dec_false fact1109)
    (dec_false fact1110) (dec_false fact1111) (dec_false fact1112) (dec_false fact1113) (dec_false
    fact1114) (dec_false fact1115) (dec_false fact1116) (dec_true fact1117) (dec_false fact1118)
    (dec_false fact1119) (dec_false fact1120) (dec_false fact1121) (dec_false fact1122) (dec_false
    fact1123) (dec_false fact1124) (dec_true fact1125) (dec_true fact1126) (dec_false fact1127)
    (dec_false fact1128) (dec_false fact1129) (dec_false fact1130) (dec_false fact1131) (dec_false
    fact1132) (dec_false fact1133) (dec_true fact1135) (dec_false fact1136) (dec_false fact1137)

/-- Existence of the indicated topological profile. -/
theorem existsRow803 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135005187 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.DispersionCantorChain)), inferInstance, realises803⟩
-- 110000000010010010110000000100: free-ultrafilter-topology

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness815 : (T0Space (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))) ∧
    (T1Space (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))) ∧ (¬(T2Space
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(RegularSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(NormalSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (PreconnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (LocallyConnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UltrafilterTopology (Filter.hyperfilter
    ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UltrafilterTopology
    (Filter.hyperfilter ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))) ∧ (¬(CompactSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)))) := ⟨fact934, fact933, fact940,
    fact943, fact946, fact949, fact957, fact963, fact966, fact972, fact1139, fact1141, fact1142,
    fact978, fact983, fact1143, fact1138, fact1144, fact953, fact981, fact1145, fact1146, fact1147,
    fact1148, fact982, fact993, fact1001, fact1004, fact955, fact1009⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises815 : Core.studyRow (TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ))
    = (fun i ↦ (135078915 : Nat).testBit i.val) :=
  Core.mk_realises 135078915 (dec_true fact934) (dec_true fact933) (dec_false fact940) (dec_false
    fact943) (dec_false fact946) (dec_false fact949) (dec_false fact957) (dec_false fact963)
    (dec_false fact966) (dec_false fact972) (dec_true fact1139) (dec_false fact1141) (dec_false
    fact1142) (dec_true fact978) (dec_false fact983) (dec_false fact1143) (dec_true fact1138)
    (dec_false fact1144) (dec_true fact953) (dec_true fact981) (dec_false fact1145) (dec_false
    fact1146) (dec_false fact1147) (dec_false fact1148) (dec_false fact982) (dec_false fact993)
    (dec_false fact1001) (dec_true fact1004) (dec_false fact955) (dec_false fact1009)

/-- Existence of the indicated topological profile. -/
theorem existsRow815 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135078915 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterTopology (Filter.hyperfilter ℕ)), inferInstance, realises815⟩
-- 111111000000000000011000000100: sum(erdos-norm-extension, mysior-space)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard04
