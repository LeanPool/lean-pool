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
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrder
public import LeanPool.TopologyByExample.Spaces.LongLexicographicProduct
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart01
import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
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
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2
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
public import LeanPool.TopologyByExample.Theorems.PathlessCone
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
import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic11 _ _ _ fact1632 fact2264 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2265 («conditional_rule.wedge-strongly-connected» (X
    := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : TopologyByExample.TotallyPathDisconnectedSpace (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1615 Shared02.fact1017
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2196 («conditional_rule.wedge-totally-disconnected»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2198 («conditional_rule.wedge-totally-separated» (X
    := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2200 («conditional_rule.wedge-zero-dimensional» (X
    := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2202 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(DiscreteTopology (sp10)) :=
  propLogic187 _ _ _ _ _ fact1618 fact2244 fact1649 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact1648 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic187 _ _ _ _ _ fact1618 fact2244 fact2206 («conditional_rule.wedge-completely-metrizable»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic185 _ _ _ _ _ fact1618 fact2244 fact1667 Shared02.fact1001
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLexicographicRay))
    (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(CompactSpace (sp10)) :=
  propLogic187 _ _ _ _ _ fact1618 fact2244 fact1639 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(ParacompactSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact1670 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic53 _ _ _ _ fact1626 fact1625 fact1641 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LongLexicographicRay) :=
  propLogic1 _ _ fact2278 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : T0Space (sp78) :=
  propLogic137 _ _ _ Shared03.fact784 fact1 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : T1Space (sp78) :=
  propLogic137 _ _ _ Shared03.fact760 fact4 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : T2Space (sp78) :=
  propLogic137 _ _ _ Shared03.fact759 fact3 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(T25Space (sp78)) :=
  propLogic93 _ _ _ fact7 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic93 _ _ _ fact11 («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(RegularSpace (sp78)) :=
  propLogic93 _ _ _ fact13 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(CompletelyRegularSpace (sp78)) :=
  propLogic93 _ _ _ fact15 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(NormalSpace (sp78)) :=
  propLogic93 _ _ _ fact20 («conditional_rule.sum-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(CompletelyNormalSpace (sp78)) :=
  propLogic93 _ _ _ fact22 («conditional_rule.sum-completely-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(PerfectlyNormalSpace (sp78)) :=
  propLogic93 _ _ _ fact24 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

private theorem condition2290 : Nonempty ℚ := by
  have h4737 : Nonempty ℚ := inferInstance
  exact h4737

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(PreconnectedSpace (sp78)) :=
  have _h4738 : Nonempty ℚ := condition2290
  have _h4739 : Nonempty TopologyByExample.MisraE0 := condition8
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.PathPreconnectedSpace (sp78)) :=
  have _h4742 : Nonempty ℚ := condition2290
  have _h4743 : Nonempty TopologyByExample.MisraE0 := condition8
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic0 _ _ fact2292 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(LocallyConnectedSpace (sp78)) :=
  propLogic93 _ _ _ fact37 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(LocallyPathConnectedSpace (sp78)) :=
  propLogic93 _ _ _ fact39 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp78)) :=
  propLogic93 _ _ _ fact1112 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic0 _ _ fact2291 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact2297 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  have _h4758 : Nonempty ℚ := condition2290
  have _h4759 : Nonempty TopologyByExample.MisraE0 := condition8
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : TopologyByExample.TotallyPathDisconnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact1059 fact979 («conditional_rule.sum-totally-path-disconnected» (X
    := (ℚ)) (Y := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : TotallyDisconnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact786 fact34 («conditional_rule.sum-totally-disconnected» (X :=
    (ℚ)) (Y := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic93 _ _ _ fact48 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(ZeroDimensionalSpace (sp78)) :=
  propLogic93 _ _ _ fact50 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(DiscreteTopology (sp78)) :=
  propLogic93 _ _ _ fact36 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic93 _ _ _ fact54 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic93 _ _ _ fact56 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact1054 fact18 («conditional_rule.sum-countably-metacompact» (X :=
    (ℚ)) (Y := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(CompactSpace (sp78)) :=
  propLogic93 _ _ _ fact60 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(ParacompactSpace (sp78)) :=
  propLogic93 _ _ _ fact62 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : T0Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact998 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : T1Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact993 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : T2Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact954 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : T25Space (sp79) :=
  propLogic138 _ _ _ Shared03.fact1002 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : TopologyByExample.FunctionallyHausdorffSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact978 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : RegularSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact991 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(CompletelyRegularSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(NormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(CompletelyNormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(PerfectlyNormalSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(PreconnectedSpace (sp79)) :=
  have _h4804 : Nonempty TopologyByExample.Mysior := condition520
  have _h4805 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.PathPreconnectedSpace (sp79)) :=
  have _h4808 : Nonempty TopologyByExample.Mysior := condition520
  have _h4809 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologyByExample.ArcConnectedSpace (sp79)) :=
  propLogic0 _ _ fact2322 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(LocallyConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(LocallyPathConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp79)) :=
  propLogic100 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TopologyByExample.BiconnectedSpace (sp79)) :=
  propLogic0 _ _ fact2321 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(TopologyByExample.HasDispersionPoint (sp79)) :=
  propLogic1 _ _ fact2327 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologyByExample.StronglyConnectedSpace (sp79)) :=
  have _h4824 : Nonempty TopologyByExample.Mysior := condition520
  have _h4825 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : TopologyByExample.TotallyPathDisconnectedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact952 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : TotallyDisconnectedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact951 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : TotallySeparatedSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact950 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(ZeroDimensionalSpace (sp79)) :=
  propLogic100 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.ScatteredSpace (sp79)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(DiscreteTopology (sp79)) :=
  propLogic100 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(TopologicalSpace.MetrizableSpace (sp79)) :=
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp79)) :=
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : TopologyByExample.CountablyMetacompactSpace (sp79) :=
  propLogic138 _ _ _ Shared03.fact969 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(CompactSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(ParacompactSpace (sp79)) :=
  propLogic100 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(T0Space (sp71)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(T1Space (sp71)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(T2Space (sp71)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(T25Space (sp71)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : RegularSpace (sp71) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact644 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : CompletelyRegularSpace (sp71) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact625 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(NormalSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(PreconnectedSpace (sp71)) :=
  have _h4870 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h4871 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h4874 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h4875 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact2352 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(LocallyConnectedSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact640 («conditional_rule.sum-locally-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact641 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact2351 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact2357 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h4890 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h4891 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ZeroDimensionalSpace (sp71) :=
  propLogic137 _ _ _ Shared03.fact680 Shared02.fact624 («conditional_rule.sum-zero-dimensional» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(DiscreteTopology (sp71)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic137 _ _ _ Shared03.fact1180 Shared02.fact621
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(CompactSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact616 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(ParacompactSpace (sp71)) :=
  propLogic93 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : T0Space (sp77) :=
  propLogic138 _ _ _ Shared02.fact637 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : T1Space (sp77) :=
  propLogic138 _ _ _ Shared02.fact645 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : T2Space (sp77) :=
  propLogic138 _ _ _ Shared02.fact630 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : T25Space (sp77) :=
  propLogic138 _ _ _ Shared02.fact649 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : TopologyByExample.FunctionallyHausdorffSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact638 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : RegularSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact644 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : CompletelyRegularSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact625 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(NormalSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(CompletelyNormalSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(PreconnectedSpace (sp77)) :=
  have _h4936 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  have _h4937 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h4940 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  have _h4941 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MADPsiSpace))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact2382 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(LocallyConnectedSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact640 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(LocallyPathConnectedSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact641 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact639 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact2381 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic1 _ _ fact2387 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h4956 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  have _h4957 : Nonempty ℚ := condition2290
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : TopologyByExample.TotallyPathDisconnectedSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact647 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : TotallyDisconnectedSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact646 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TotallySeparatedSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact648 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ZeroDimensionalSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact624 Shared03.fact783 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(DiscreteTopology (sp77)) :=
  propLogic100 _ _ _ Shared02.fact629 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact619 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact620 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic138 _ _ _ Shared02.fact621 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(CompactSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact616 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(ParacompactSpace (sp77)) :=
  propLogic100 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.MisraE0) :=
  propLogic0 _ _ fact31 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.MisraE0) :=
  propLogic8 _ _ _ fact0 fact28 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.MisraE0) :=
  propLogic1 _ _ fact2402 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Mysior) :=
  propLogic8 _ _ _ Shared00.fact700 Shared00.fact706 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Mysior) :=
  propLogic1 _ _ fact2404 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.MADPsiSpace) :=
  propLogic0 _ _ fact1270 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ fact2406 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2408 : ¬(IndiscreteTopology TopologyByExample.MADPsiSpace) :=
  propLogic0 _ _ Shared02.fact618 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.MADPsiSpace) :=
  propLogic48 _ _ _ Shared02.fact625 fact2408 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2410 : TopologyByExample.HasClosedPoint (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

private theorem fact2411 : ¬(T0Space ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic93 _ _ _ Shared03.fact652 («conditional_rule.sum-t0» (X := (TopologyByExample.Appert))
    (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(T0Space (sp33)) :=
  propLogic13 _ _ fact2411 («conditional_rule.open-extension-t0» (X := ((TopologyByExample.Appert)
    ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(T0Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2412 («conditional_rule.wedge-t0» (X :=
    (sp33)) (Y := (TopologyByExample.Butterfly)))

private theorem condition2414 : Nonempty (Topology.WithUpper ℕᵒᵈ) := by
  have h5012 : Nontrivial ℕᵒᵈ := inferInstanceAs (Nontrivial ℕ)
  let : Nontrivial ℕᵒᵈ := h5012
  have h5013 : Nonempty ℕᵒᵈ := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h5012
    exact (inferInstance))
  let : Nonempty ℕᵒᵈ := h5013
  have h5011 : Nonempty (Topology.WithUpper ℕᵒᵈ) := (by
    let X := ℕᵒᵈ
    let h_nontrivial := h5012
    let h_nonempty := h5013
    exact (inferInstance))
  exact h5011

private theorem condition2415 : Nonempty (sp75) := by
  have h5014 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition2414
  let : Nonempty (Topology.WithUpper ℕᵒᵈ) := h5014
  have h5015 : Nonempty (WithTopology Bool ⊤) := condition706
  let : Nonempty (WithTopology Bool ⊤) := h5015
  have h5010 : Nonempty (sp75) := inferInstance
  exact h5010

private theorem condition2416 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := by
  have h5016 : Nonempty (sp75) := condition2415
  let : Nonempty (sp75) := h5016
  have h5009 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := inferInstance
  exact h5009

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(T1Space (sp33)) :=
  have _h5017 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(T1Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2417 («conditional_rule.wedge-t1» (X :=
    (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(T2Space (sp33)) :=
  have _h5022 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(T2Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2419 («conditional_rule.wedge-t2» (X :=
    (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(T25Space (sp33)) :=
  have _h5027 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(T25Space (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2421 («conditional_rule.wedge-urysohn» (X :=
    (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  have _h5032 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact2410 Shared03.fact29 fact2423
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(RegularSpace (sp33)) :=
  have _h5037 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(RegularSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2425 («conditional_rule.wedge-regular» (X :=
    (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(CompletelyRegularSpace (sp33)) :=
  have _h5042 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact2410 Shared03.fact29 fact2427
    («conditional_rule.wedge-completely-regular» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : NormalSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : NormalSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact2410 Shared03.fact29 fact2429 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

private theorem fact2431 : CompletelyNormalSpace ((TopologyByExample.Appert) ⊕ (sp75)) :=
  propLogic137 _ _ _ Shared02.fact15 Shared03.fact604 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : CompletelyNormalSpace (sp33) :=
  propLogic14 _ _ fact2431 («conditional_rule.open-extension-completely-normal» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : CompletelyNormalSpace (sp8) :=
  propLogic185 _ _ _ _ _ fact2410 Shared03.fact29 fact2432 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(PerfectlyNormalSpace (sp33)) :=
  have _h5057 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2434
    («conditional_rule.wedge-perfectly-normal» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : PreconnectedSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : PreconnectedSpace (sp8) :=
  propLogic185 _ _ _ _ _ fact2410 Shared03.fact29 fact2436 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : TopologyByExample.PathPreconnectedSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := ((TopologyByExample.Appert)
    ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact2410 Shared03.fact29 fact2438 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

private theorem fact2440 : Countable ((TopologyByExample.Appert) ⊕ (sp75)) :=
  propLogic137 _ _ _ Shared02.fact17 Shared03.fact588 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

private theorem fact2441 : Countable (sp33) :=
  propLogic14 _ _ fact2440 («conditional_rule.open-extension-countable» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(DiscreteTopology (sp33)) :=
  have _h5076 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

private theorem fact2443 : ¬(Subsingleton (sp33)) :=
  propLogic1 _ _ fact2442 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic12 _ _ _ fact2441 fact2443 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic187 _ _ _ _ _ fact2410 Shared03.fact29 fact2444 («conditional_rule.wedge-arc-connected»
    (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

private theorem fact2446 : ¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic68 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic13 _ _ fact2446 («conditional_rule.open-extension-locally-connected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2447
    («conditional_rule.wedge-locally-connected» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

private theorem fact2449 : ¬(LocallyPathConnectedSpace ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic68 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic13 _ _ fact2449 («conditional_rule.open-extension-locally-path-connected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2450
    («conditional_rule.wedge-locally-path-connected» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact2452 : ¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic68 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic129 _ _ _ fact2452 («conditional_rule.open-extension-locally-arc-connected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic186 _ _ _ _ _ fact2410 Shared03.fact29 fact2453
    («conditional_rule.wedge-locally-arc-connected» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic8 _ _ _ fact2439 fact2455 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp8)))

private theorem fact2457 : ¬(TopologyByExample.UltraconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact36
    («conditional_rule.wedge-ultraconnected» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic141 _ _ _ _ fact2439 fact2451 fact2457 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp8)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(DiscreteTopology (sp8)) :=
  propLogic192 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact5 («conditional_rule.wedge-discrete»
    (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic191 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic192 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

private theorem fact2467 : TopologyByExample.CountablyParacompactSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic3 _ _ fact2467 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic185 _ _ _ _ _ fact2410 Shared03.fact29 fact2468 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (sp33)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(CompactSpace (sp8)) :=
  propLogic192 _ _ _ _ _ fact2410 Shared03.fact29 Shared03.fact7 («conditional_rule.wedge-compact»
    (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ParacompactSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ParacompactSpace (sp8) :=
  propLogic184 _ _ _ _ _ fact2410 Shared03.fact29 fact2471 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (sp33)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(T0Space (sp18)) :=
  propLogic97 _ _ _ Shared01.fact342 («conditional_rule.sum-t0» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(T1Space (sp18)) :=
  propLogic97 _ _ _ Shared01.fact343 («conditional_rule.sum-t1» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(T2Space (sp18)) :=
  propLogic97 _ _ _ Shared01.fact344 («conditional_rule.sum-t2» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(T25Space (sp18)) :=
  propLogic97 _ _ _ Shared01.fact345 («conditional_rule.sum-urysohn» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact346 («conditional_rule.sum-functionally-hausdorff» (X := (sp76))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : RegularSpace (sp18) :=
  propLogic138 _ _ _ Shared02.fact506 Shared01.fact360 («conditional_rule.sum-regular» (X :=
    (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : CompletelyRegularSpace (sp18) :=
  propLogic138 _ _ _ Shared02.fact488 Shared01.fact329 («conditional_rule.sum-completely-regular»
    (X := (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : NormalSpace (sp18) :=
  propLogic138 _ _ _ Shared03.fact468 Shared01.fact354 («conditional_rule.sum-normal» (X := (sp76))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : CompletelyNormalSpace (sp18) :=
  propLogic138 _ _ _ Shared03.fact429 Shared01.fact327 («conditional_rule.sum-completely-normal» (X
    := (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact351 («conditional_rule.sum-perfectly-normal» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

private theorem condition2483 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := by
  have h5157 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := inferInstance
  exact h5157

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(PreconnectedSpace (sp18)) :=
  have _h5156 : Nonempty (sp76) := condition705
  have _h5158 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  have _h5161 : Nonempty (sp76) := condition705
  have _h5162 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic0 _ _ fact2485 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : LocallyConnectedSpace (sp18) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact320 («conditional_rule.sum-locally-connected» (X
    := (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact322 («conditional_rule.sum-locally-path-connected» (X := (sp76))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact348 («conditional_rule.sum-locally-arc-connected» (X := (sp76)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic0 _ _ fact2484 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic8 _ _ _ fact2487 fact2485 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  have _h5177 : Nonempty (sp76) := condition705
  have _h5178 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact363 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact364 («conditional_rule.sum-totally-disconnected» (X := (sp76)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact365 («conditional_rule.sum-totally-separated» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact340 («conditional_rule.sum-zero-dimensional» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact361 («conditional_rule.sum-scattered» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(DiscreteTopology (sp18)) :=
  propLogic97 _ _ _ Shared01.fact341 («conditional_rule.sum-discrete» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact352 («conditional_rule.sum-metrizable» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic97 _ _ _ Shared01.fact323 («conditional_rule.sum-completely-metrizable» (X := (sp76)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic138 _ _ _ Shared03.fact445 Shared01.fact339
    («conditional_rule.sum-countably-metacompact» (X := (sp76)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : CompactSpace (sp18) :=
  propLogic138 _ _ _ Shared03.fact442 Shared01.fact318 («conditional_rule.sum-compact» (X :=
    (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ParacompactSpace (sp18) :=
  propLogic138 _ _ _ Shared02.fact504 Shared01.fact356 («conditional_rule.sum-paracompact» (X :=
    (sp76)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : T0Space (sp45) :=
  propLogic178 _ _ Shared03.fact941 Shared03.fact941 («conditional_rule.sum-t0» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : T1Space (sp45) :=
  propLogic178 _ _ Shared00.fact657 Shared00.fact657 («conditional_rule.sum-t1» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : T2Space (sp45) :=
  propLogic178 _ _ Shared01.fact890 Shared01.fact890 («conditional_rule.sum-t2» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : T25Space (sp45) :=
  propLogic178 _ _ Shared00.fact666 Shared00.fact666 («conditional_rule.sum-urysohn» (X := (sp76))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : TopologyByExample.FunctionallyHausdorffSpace (sp45) :=
  propLogic178 _ _ Shared00.fact636 Shared00.fact636 («conditional_rule.sum-functionally-hausdorff»
    (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : RegularSpace (sp45) :=
  propLogic178 _ _ Shared02.fact506 Shared02.fact506 («conditional_rule.sum-regular» (X := (sp76))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : CompletelyRegularSpace (sp45) :=
  propLogic178 _ _ Shared02.fact488 Shared02.fact488 («conditional_rule.sum-completely-regular» (X
    := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : NormalSpace (sp45) :=
  propLogic178 _ _ Shared03.fact468 Shared03.fact468 («conditional_rule.sum-normal» (X := (sp76))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : CompletelyNormalSpace (sp45) :=
  propLogic178 _ _ Shared03.fact429 Shared03.fact429 («conditional_rule.sum-completely-normal» (X
    := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic179 _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(PreconnectedSpace (sp45)) :=
  have _h5223 : Nonempty (sp76) := condition705
  have _h5224 : Nonempty (sp76) := condition705
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h5227 : Nonempty (sp76) := condition705
  have _h5228 : Nonempty (sp76) := condition705
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact2515 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : LocallyConnectedSpace (sp45) :=
  propLogic178 _ _ Shared03.fact417 Shared03.fact417 («conditional_rule.sum-locally-connected» (X
    := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic179 _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X := (sp76)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic179 _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (sp76)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2514 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X := (sp76))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact2505 fact2521 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h5245 : Nonempty (sp76) := condition705
  have _h5246 : Nonempty (sp76) := condition705
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (sp76)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (sp76)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic179 _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(DiscreteTopology (sp45)) :=
  propLogic179 _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic179 _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (sp76)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic178 _ _ Shared03.fact445 Shared03.fact445 («conditional_rule.sum-countably-metacompact»
    (X := (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : CompactSpace (sp45) :=
  propLogic178 _ _ Shared03.fact442 Shared03.fact442 («conditional_rule.sum-compact» (X := (sp76))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ParacompactSpace (sp45) :=
  propLogic178 _ _ Shared02.fact504 Shared02.fact504 («conditional_rule.sum-paracompact» (X :=
    (sp76)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(T0Space (sp28)) :=
  propLogic47 _ _ Shared03.fact922 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(T1Space (sp28)) :=
  propLogic1 _ _ fact2534 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp28)))

private theorem fact2536 : WeaklyLocallyCompactSpace (sp52) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X := (sp76)))

private theorem fact2537 : WeaklyLocallyCompactSpace (sp28) :=
  propLogic45 _ _ _ Shared03.fact922 fact2536
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(RegularSpace (sp28)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact932
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(T2Space (sp28)) :=
  propLogic39 _ _ _ fact2537 fact2538 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(T25Space (sp28)) :=
  propLogic1 _ _ fact2539 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic0 _ _ fact2540 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic44 _ _ _ Shared03.fact922 Shared03.fact916
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : NormalSpace (sp28) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact928
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : CompletelyNormalSpace (sp28) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact915
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact931
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : PreconnectedSpace (sp28) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact917
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact930
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic24 _ _ Shared03.fact922 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : LocallyConnectedSpace (sp28) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact925
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact926
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic24 _ _ Shared03.fact922 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact2552 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic0 _ _ fact2555 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic1 _ _ fact2539 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic47 _ _ Shared03.fact922 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic0 _ _ fact2534 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(DiscreteTopology (sp28)) :=
  propLogic0 _ _ fact2558 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic0 _ _ fact2538 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic8 _ _ _ fact2549 fact2550 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact919
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : CompactSpace (sp28) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact912
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ParacompactSpace (sp28) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact929
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : CompactSpace (TopologyByExample.IndiscreteTailBlowUp (sp76)) :=
  propLogic61 _ _ _ Shared03.fact408 Shared03.fact442
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(T0Space (sp26)) :=
  propLogic47 _ _ Shared03.fact922 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(T1Space (sp26)) :=
  propLogic1 _ _ fact2567 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp26)))

private theorem fact2569 : WeaklyLocallyCompactSpace (sp26) :=
  propLogic45 _ _ _ Shared03.fact922 fact2536
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(RegularSpace (sp26)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact932
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(T2Space (sp26)) :=
  propLogic39 _ _ _ fact2569 fact2570 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(T25Space (sp26)) :=
  propLogic1 _ _ fact2571 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic0 _ _ fact2572 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic44 _ _ _ Shared03.fact922 Shared03.fact916
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : NormalSpace (sp26) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact928
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : CompletelyNormalSpace (sp26) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact915
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact931
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : PreconnectedSpace (sp26) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact917
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact930
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : TopologyByExample.ArcConnectedSpace (sp26) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact911
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : LocallyConnectedSpace (sp26) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact925
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic46 _ _ _ Shared03.fact922 Shared03.fact926
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic24 _ _ Shared03.fact922 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact2584 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic47 _ _ Shared03.fact922
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic0 _ _ fact2587 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic1 _ _ fact2571 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic47 _ _ Shared03.fact922 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic0 _ _ fact2567 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(DiscreteTopology (sp26)) :=
  propLogic0 _ _ fact2590 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic0 _ _ fact2570 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic8 _ _ _ fact2581 fact2582 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact919
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : CompactSpace (sp26) :=
  propLogic43 _ _ _ Shared03.fact922 Shared03.fact912
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ParacompactSpace (sp26) :=
  propLogic45 _ _ _ Shared03.fact922 Shared03.fact929
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : T0Space (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact941 Shared03.fact942
    («conditional_rule.wedge-t0» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(T1Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact943
    («conditional_rule.wedge-t1» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(T2Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact944
    («conditional_rule.wedge-t2» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(T25Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact948
    («conditional_rule.wedge-urysohn» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact921
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(RegularSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact932
    («conditional_rule.wedge-regular» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact916
    («conditional_rule.wedge-completely-regular» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : NormalSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact468 Shared03.fact928
    («conditional_rule.wedge-normal» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : CompletelyNormalSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact429 Shared03.fact915
    («conditional_rule.wedge-completely-normal» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : PreconnectedSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact437 Shared03.fact917
    («conditional_rule.wedge-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact455 Shared03.fact930
    («conditional_rule.wedge-path-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : TopologyByExample.ArcConnectedSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact454 Shared03.fact911
    («conditional_rule.wedge-arc-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : LocallyConnectedSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact417 Shared03.fact925
    («conditional_rule.wedge-locally-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h5429 : Nontrivial (sp76) := condition491
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact437 Shared03.fact917
    fact861 («conditional_rule.wedge-not-biconnected-right» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact2614 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(DiscreteTopology (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact445 Shared03.fact919
    («conditional_rule.wedge-countably-metacompact» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : CompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared03.fact442 Shared03.fact912
    («conditional_rule.wedge-compact» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ParacompactSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact922 Shared02.fact504 Shared03.fact929
    («conditional_rule.wedge-paracompact» (X := (sp76)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic12 _ _ _ Shared00.fact657 Shared00.fact663 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp76)))

private theorem fact2629 : ¬(Finite ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic68 _ _ _ Shared02.fact27 («conditional_rule.sum-finite» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

private theorem fact2630 : ¬(Finite (sp33)) :=
  propLogic13 _ _ fact2629 («conditional_rule.open-extension-finite» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic196 _ _ _ fact2412 fact2630 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp33)) (h2 := h2))

private theorem fact2632 : ¬(TotallyDisconnectedSpace ((TopologyByExample.Appert) ⊕ (sp75))) :=
  propLogic93 _ _ _ Shared03.fact658 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic62 _ _ fact2632 («conditional_rule.open-extension-dispersion-point» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : TopologyByExample.StronglyConnectedSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  have _h5472 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(TotallyDisconnectedSpace (sp33)) :=
  have _h5475 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(TotallySeparatedSpace (sp33)) :=
  have _h5478 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(ZeroDimensionalSpace (sp33)) :=
  have _h5481 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

private theorem fact2639 : ¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕
    (sp75))) :=
  propLogic93 _ _ _ Shared03.fact648 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic13 _ _ fact2639 («conditional_rule.open-extension-scattered» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  have _h5488 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := ((TopologyByExample.Appert)
    ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  have _h5491 : Nonempty ((TopologyByExample.Appert) ⊕ (sp75)) := condition2416
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    ((TopologyByExample.Appert) ⊕ (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : CompactSpace (sp33) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := ((TopologyByExample.Appert) ⊕
    (sp75))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(T0Space (sp30)) :=
  propLogic13 _ _ Shared01.fact342 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(T1Space (sp30)) :=
  have _h5498 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(T2Space (sp30)) :=
  have _h5501 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(T25Space (sp30)) :=
  have _h5504 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  have _h5507 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(RegularSpace (sp30)) :=
  have _h5510 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(CompletelyRegularSpace (sp30)) :=
  have _h5513 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : NormalSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : CompletelyNormalSpace (sp30) :=
  propLogic14 _ _ Shared01.fact327 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(PerfectlyNormalSpace (sp30)) :=
  have _h5520 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : PreconnectedSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : TopologyByExample.ArcConnectedSpace (sp30) :=
  propLogic91 _ _ _ Shared01.fact315 Shared01.fact363
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : LocallyConnectedSpace (sp30) :=
  propLogic14 _ _ Shared01.fact320 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic13 _ _ Shared01.fact322 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic129 _ _ _ Shared01.fact348 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic182 _ _ _ Shared01.fact335 Shared01.fact316
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic62 _ _ Shared01.fact364 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : TopologyByExample.StronglyConnectedSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  have _h5541 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TotallyDisconnectedSpace (sp30)) :=
  have _h5544 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TotallySeparatedSpace (sp30)) :=
  have _h5547 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(ZeroDimensionalSpace (sp30)) :=
  have _h5550 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic13 _ _ Shared01.fact361 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ¬(DiscreteTopology (sp30)) :=
  have _h5555 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  have _h5558 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  have _h5561 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (sp76)) := condition2483
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

private theorem fact2671 : TopologyByExample.CountablyParacompactSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic3 _ _ fact2671 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : CompactSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ParacompactSpace (sp30) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.IndiscreteLoopBlowUp (sp76))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic182 _ _ _ Shared03.fact437 fact2628
    («conditional_rule.open-extension-biconnected-reflection» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(T0Space (sp50)) :=
  propLogic13 _ _ Shared03.fact652 («conditional_rule.open-extension-t0» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(T1Space (sp50)) :=
  have _h5576 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(T2Space (sp50)) :=
  have _h5579 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(T25Space (sp50)) :=
  have _h5582 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  have _h5585 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(RegularSpace (sp50)) :=
  have _h5588 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(CompletelyRegularSpace (sp50)) :=
  have _h5591 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : NormalSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : CompletelyNormalSpace (sp50) :=
  propLogic14 _ _ Shared03.fact604 («conditional_rule.open-extension-completely-normal» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(PerfectlyNormalSpace (sp50)) :=
  have _h5598 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : PreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp75)))

private theorem fact2688 : Countable (sp50) :=
  propLogic14 _ _ Shared03.fact588 («conditional_rule.open-extension-countable» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(DiscreteTopology (sp50)) :=
  have _h5609 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp75)))

private theorem fact2690 : ¬(Subsingleton (sp50)) :=
  propLogic1 _ _ fact2689 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic12 _ _ _ fact2688 fact2690 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : LocallyConnectedSpace (sp50) :=
  propLogic14 _ _ Shared03.fact632 («conditional_rule.open-extension-locally-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : LocallyPathConnectedSpace (sp50) :=
  propLogic14 _ _ Shared03.fact633 («conditional_rule.open-extension-locally-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic129 _ _ _ Shared03.fact627 («conditional_rule.open-extension-locally-arc-connected» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic182 _ _ _ Shared03.fact616 fact925
    («conditional_rule.open-extension-biconnected-reflection» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic62 _ _ Shared03.fact658 («conditional_rule.open-extension-dispersion-point» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : TopologyByExample.StronglyConnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  have _h5626 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(TotallyDisconnectedSpace (sp50)) :=
  have _h5629 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(TotallySeparatedSpace (sp50)) :=
  have _h5632 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h5635 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic13 _ _ Shared03.fact648 («conditional_rule.open-extension-scattered» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  have _h5640 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  have _h5643 : Nonempty (sp75) := condition2415
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp75)))

private theorem fact2705 : TopologyByExample.CountablyParacompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic3 _ _ fact2705 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : CompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ParacompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp75)))

private theorem fact2709 : T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ Shared02.fact637 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : T0Space (sp42) :=
  propLogic14 _ _ fact2709 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2711 : TopologyByExample.KCSpace TopologyByExample.MADPsiSpace :=
  propLogic3 _ _ Shared02.fact630 (fun _ ↦ «conditional_rule.t2-implies-kc» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2712 : TopologyByExample.WellFilteredSpace TopologyByExample.MADPsiSpace :=
  propLogic4 _ _ fact2711 (fun _ ↦ «conditional_rule.kc-implies-well-filtered» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2713 : TopologyByExample.WellFilteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ fact2712 («conditional_rule.open-extension-well-filtered» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2714 : TopologyByExample.WellFilteredSpace (sp42) :=
  propLogic14 _ _ fact2713 («conditional_rule.open-extension-well-filtered» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2715 : TopologyByExample.CoherentSpace TopologyByExample.MADPsiSpace :=
  propLogic3 _ _ fact2711 (fun _ ↦ «conditional_rule.kc-implies-coherent» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2716 : TopologyByExample.CoherentSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ fact2715 («conditional_rule.open-extension-coherent» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2717 : TopologyByExample.CoherentSpace (sp42) :=
  propLogic14 _ _ fact2716 («conditional_rule.open-extension-coherent» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2718 : LocallyCompactSpace TopologyByExample.MADPsiSpace :=
  propLogic5 _ _ _ Shared02.fact644 Shared02.fact643 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-locally-compact» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2719 : LocallyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ fact2718 («conditional_rule.open-extension-locally-compact» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2720 : LocallyCompactSpace (sp42) :=
  propLogic14 _ _ fact2719 («conditional_rule.open-extension-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : CompactSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))

private theorem fact2722 : TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ Shared02.fact636 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : TopologyByExample.ScatteredSpace (sp42) :=
  propLogic14 _ _ fact2722 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2724 : FirstCountableTopology (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ Shared02.fact631 («conditional_rule.open-extension-first-countable» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2725 : FirstCountableTopology (sp42) :=
  propLogic14 _ _ fact2724 («conditional_rule.open-extension-first-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2726 : Cardinal.mk TopologyByExample.MADPsiSpace = Cardinal.continuum :=
    TopologyByExample.MADPsiSpace.cardinality_continuum

private theorem fact2727 : ¬(Cardinal.mk TopologyByExample.MADPsiSpace < Cardinal.continuum) :=
  propLogic40 _ _ fact2726 (fun h1 ↦
    «conditional_rule.cardinality-c-implies-not-cardinality-less-than-c» (X :=
    (TopologyByExample.MADPsiSpace)) (h1 := h1))

private theorem fact2728 : ¬(Countable TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ fact2727 (fun _ ↦ «conditional_rule.countable-implies-cardinality-less-than-c» (X
    := (TopologyByExample.MADPsiSpace)))

private theorem fact2729 : ¬(Countable (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ fact2728 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2730 : ¬(Countable (sp42)) :=
  propLogic13 _ _ fact2729 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(T2Space (sp42)) :=
  propLogic245 _ _ _ _ _ fact2721 fact2723 fact2725 fact2730 (fun _ _ _ _ ↦
    «conditional_rule.compact-t2-scattered-first-countable-implies-countable» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(T1Space (sp42)) :=
  propLogic246 _ _ _ _ _ fact2714 fact2717 fact2720 fact2731 (fun _ _ _ _ ↦
    «conditional_rule.t1-well-filtered-coherent-locally-compact-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact2731 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : TopologyByExample.StronglyConnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2735 : ¬(Finite TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ Shared02.fact616 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2736 : ¬(Finite (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ fact2735 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2737 : ¬(Finite (sp42)) :=
  propLogic13 _ _ fact2736 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2738 : ¬(Subsingleton (sp42)) :=
  propLogic1 _ _ fact2737 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic12 _ _ _ fact2734 fact2738 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(RegularSpace (sp42)) :=
  propLogic12 _ _ _ fact2710 fact2733 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (sp42)))

private theorem fact2741 : ¬(LindelofSpace TopologyByExample.MADPsiSpace) :=
  propLogic2 _ _ _ Shared02.fact644 Shared02.fact622 (fun _ _ ↦
    «conditional_rule.regular-lindelof-implies-normal» (X := (TopologyByExample.MADPsiSpace)))

private theorem fact2742 : ¬(SecondCountableTopology TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ fact2741 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2743 : ¬(SecondCountableTopology (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ fact2742 («conditional_rule.open-extension-second-countable» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2744 : ¬(SecondCountableTopology (sp42)) :=
  propLogic13 _ _ fact2743 («conditional_rule.open-extension-second-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2745 : ¬(IndiscreteTopology (sp42)) :=
  propLogic0 _ _ fact2744 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic2 _ _ _ fact2734 fact2745 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : NormalSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))

private theorem fact2748 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ Shared02.fact623 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic13 _ _ fact2748 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic1 _ _ fact2749 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : PreconnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic8 _ _ _ fact2723 fact2738 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp42)))

private theorem fact2754 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ Shared02.fact640 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic13 _ _ fact2754 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2756 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  propLogic13 _ _ Shared02.fact641 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic13 _ _ fact2756 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2758 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))) :=
  propLogic129 _ _ _ Shared02.fact639 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic129 _ _ _ fact2758 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2760 : TopologyByExample.UltraconnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-ultraconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

private theorem fact2761 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))) :=
  have _h5758 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic62 _ _ fact2761 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic247 _ _ _ _ fact2760 fact2762 fact2749 (fun _ _ h3 ↦
    «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X :=
    (sp42)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic48 _ _ _ fact2752 fact2738 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact2755 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic9 _ _ _ fact2751 fact2765 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact2731 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic9 _ _ _ fact2751 fact2745 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp42)))

private theorem fact2769 : TopologicalSpace.SeparableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)) :=
  propLogic14 _ _ Shared02.fact626 («conditional_rule.open-extension-separable» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2770 : TopologicalSpace.SeparableSpace (sp42) :=
  propLogic14 _ _ fact2769 («conditional_rule.open-extension-separable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic38 _ _ _ fact2770 fact2744 (fun _ _ ↦
    «conditional_rule.separable-metrizable-implies-second-countable» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2771 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp42)))

private theorem fact2773 : TopologyByExample.CountablyParacompactSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic3 _ _ fact2773 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ParacompactSpace (sp42) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : T0Space (sp67) :=
  propLogic14 _ _ Shared03.fact998 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(T1Space (sp67)) :=
  have _h5789 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ¬(T2Space (sp67)) :=
  have _h5792 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(T25Space (sp67)) :=
  have _h5795 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp67)) :=
  have _h5798 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : ¬(RegularSpace (sp67)) :=
  have _h5801 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(CompletelyRegularSpace (sp67)) :=
  have _h5804 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : NormalSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(CompletelyNormalSpace (sp67)) :=
  propLogic13 _ _ Shared03.fact971 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(PerfectlyNormalSpace (sp67)) :=
  have _h5811 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : PreconnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : TopologyByExample.PathPreconnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  have _h5818 : Nonempty TopologyByExample.Mysior := condition520
  propLogic24 _ _ Shared03.fact952
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(LocallyConnectedSpace (sp67)) :=
  propLogic13 _ _ Shared03.fact982 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic13 _ _ Shared00.fact703 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic129 _ _ _ Shared00.fact701 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : TopologyByExample.HasDispersionPoint (sp67) :=
  propLogic64 _ _ Shared03.fact951 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : TopologyByExample.BiconnectedSpace (sp67) :=
  propLogic3 _ _ fact2792 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : TopologyByExample.StronglyConnectedSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  have _h5833 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TotallyDisconnectedSpace (sp67)) :=
  have _h5836 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(TotallySeparatedSpace (sp67)) :=
  have _h5839 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(ZeroDimensionalSpace (sp67)) :=
  have _h5842 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : TopologyByExample.ScatteredSpace (sp67) :=
  propLogic14 _ _ Shared00.fact700 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(DiscreteTopology (sp67)) :=
  have _h5847 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  have _h5850 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  have _h5853 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.Mysior)))

private theorem fact2803 : TopologyByExample.CountablyParacompactSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic3 _ _ fact2803 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : CompactSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ParacompactSpace (sp67) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (TopologyByExample.Mysior)))
-- 111000000000000000000000000000: product(misra-e0, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness3 : (T0Space ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane))) ∧
    (T1Space ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane))) ∧ (T2Space
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane))) ∧ (¬(T25Space
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.MisraE0)
    × (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.MisraE0) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)))) := ⟨fact2, fact5, fact6,
    fact10, fact12, fact14, fact16, fact21, fact23, fact25, fact30, fact32, fact33, fact38, fact40,
    fact41, fact43, fact44, fact45, fact46, fact47, fact49, fact51, fact52, fact53, fact55, fact57,
    fact58, fact61, fact63⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises3 : Core.studyRow ((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane))
    = (fun i ↦ (7 : Nat).testBit i.val) :=
  Core.mk_realises 7 (dec_true fact2) (dec_true fact5) (dec_true fact6) (dec_false fact10)
    (dec_false fact12) (dec_false fact14) (dec_false fact16) (dec_false fact21) (dec_false fact23)
    (dec_false fact25) (dec_false fact30) (dec_false fact32) (dec_false fact33) (dec_false fact38)
    (dec_false fact40) (dec_false fact41) (dec_false fact43) (dec_false fact44) (dec_false fact45)
    (dec_false fact46) (dec_false fact47) (dec_false fact49) (dec_false fact51) (dec_false fact52)
    (dec_false fact53) (dec_false fact55) (dec_false fact57) (dec_false fact58) (dec_false fact61)
    (dec_false fact63)

/-- Existence of the indicated topological profile. -/
theorem existsRow3 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.MisraE0) × (TopologyByExample.RadialPlane)), inferInstance, realises3⟩
-- 000001100000000000000000000000: indiscrete-loop-blowup(naturals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness9 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)))) := ⟨fact66, fact67, fact68, fact69, fact70,
    fact71, fact72, fact73, fact74, fact75, fact79, fact81, fact83, fact86, fact88, fact89, fact90,
    fact91, fact92, fact93, fact94, fact95, fact96, fact97, fact99, fact100, fact101, fact102,
    fact104, fact105⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises9 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.NaturalsContinuumPower)) = (fun i ↦ (96 : Nat).testBit i.val) :=
  Core.mk_realises 96 (dec_false fact66) (dec_false fact67) (dec_false fact68) (dec_false fact69)
    (dec_false fact70) (dec_true fact71) (dec_true fact72) (dec_false fact73) (dec_false fact74)
    (dec_false fact75) (dec_false fact79) (dec_false fact81) (dec_false fact83) (dec_false fact86)
    (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92)
    (dec_false fact93) (dec_false fact94) (dec_false fact95) (dec_false fact96) (dec_false fact97)
    (dec_false fact99) (dec_false fact100) (dec_false fact101) (dec_false fact102) (dec_false
    fact104) (dec_false fact105)

/-- Existence of the indicated topological profile. -/
theorem existsRow9 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (96 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.NaturalsContinuumPower)),
    inferInstance, realises9⟩
-- 111111100000000000000000000000: sum( naturals-continuum-power, uniform-cone(
--   naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness10 : (T0Space ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧ (T1Space
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T25Space
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompactSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact107, fact109, fact111, fact113, fact115,
    fact117, fact119, fact120, fact121, fact122, fact124, fact125, fact126, fact127, fact128,
    fact130, fact131, fact137, fact138, fact136, fact143, fact145, fact147, fact148, fact149,
    fact150, fact151, fact152, fact153, fact154⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises10 : Core.studyRow ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (127 :
    Nat).testBit i.val) :=
  Core.mk_realises 127 (dec_true fact107) (dec_true fact109) (dec_true fact111) (dec_true fact113)
    (dec_true fact115) (dec_true fact117) (dec_true fact119) (dec_false fact120) (dec_false
    fact121) (dec_false fact122) (dec_false fact124) (dec_false fact125) (dec_false fact126)
    (dec_false fact127) (dec_false fact128) (dec_false fact130) (dec_false fact131) (dec_false
    fact137) (dec_false fact138) (dec_false fact136) (dec_false fact143) (dec_false fact145)
    (dec_false fact147) (dec_false fact148) (dec_false fact149) (dec_false fact150) (dec_false
    fact151) (dec_false fact152) (dec_false fact153) (dec_false fact154)

/-- Existence of the indicated topological profile. -/
theorem existsRow10 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (127 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.NaturalsContinuumPower) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises10⟩
-- 000001100010000000000000000000: indiscrete-loop-blowup(pathless-cone(naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness28 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact156, fact157, fact158, fact159, fact160,
    fact162, fact164, fact166, fact168, fact170, fact172, fact177, fact179, fact181, fact183,
    fact184, fact185, fact186, fact187, fact188, fact189, fact190, fact191, fact192, fact195,
    fact196, fact197, fact199, fact201, fact203⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises28 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (1120 :
    Nat).testBit i.val) :=
  Core.mk_realises 1120 (dec_false fact156) (dec_false fact157) (dec_false fact158) (dec_false
    fact159) (dec_false fact160) (dec_true fact162) (dec_true fact164) (dec_false fact166)
    (dec_false fact168) (dec_false fact170) (dec_true fact172) (dec_false fact177) (dec_false
    fact179) (dec_false fact181) (dec_false fact183) (dec_false fact184) (dec_false fact185)
    (dec_false fact186) (dec_false fact187) (dec_false fact188) (dec_false fact189) (dec_false
    fact190) (dec_false fact191) (dec_false fact192) (dec_false fact195) (dec_false fact196)
    (dec_false fact197) (dec_false fact199) (dec_false fact201) (dec_false fact203)

/-- Existence of the indicated topological profile. -/
theorem existsRow28 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1120 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises28⟩
-- 111111100010000000000000000000: wedge(unit-interval, pathless-cone(naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness29 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact205,
    fact207, fact209, fact211, fact213, fact214, fact215, fact216, fact217, fact218, fact219,
    fact220, fact221, fact222, fact223, fact225, fact227, fact228, fact232, fact226, fact235,
    fact237, fact240, fact242, fact243, fact245, fact247, fact248, fact249, fact250⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises29 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (1151 :
    Nat).testBit i.val) :=
  Core.mk_realises 1151 (dec_true fact205) (dec_true fact207) (dec_true fact209) (dec_true fact211)
    (dec_true fact213) (dec_true fact214) (dec_true fact215) (dec_false fact216) (dec_false
    fact217) (dec_false fact218) (dec_true fact219) (dec_false fact220) (dec_false fact221)
    (dec_false fact222) (dec_false fact223) (dec_false fact225) (dec_false fact227) (dec_false
    fact228) (dec_false fact232) (dec_false fact226) (dec_false fact235) (dec_false fact237)
    (dec_false fact240) (dec_false fact242) (dec_false fact243) (dec_false fact245) (dec_false
    fact247) (dec_false fact248) (dec_false fact249) (dec_false fact250)

/-- Existence of the indicated topological profile. -/
theorem existsRow29 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1151 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises29⟩
-- 000000011010000000000000000000: indiscrete-tail-blowup( wedge( mixed-ray, wedge(
--   knaster-kuratowski-fan, pseudo-arc)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness34 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space))))))
    := ⟨fact252, fact253, fact254, fact255, fact256, fact259, fact261, fact264, fact267, fact269,
    fact272, fact275, fact276, fact279, fact282, fact283, fact284, fact285, fact286, fact287,
    fact288, fact289, fact290, fact291, fact295, fact296, fact297, fact299, fact301, fact303⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises34 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.PseudoArcConstruction.Space)))) = (fun i ↦ (1408 : Nat).testBit i.val) :=
  Core.mk_realises 1408 (dec_false fact252) (dec_false fact253) (dec_false fact254) (dec_false
    fact255) (dec_false fact256) (dec_false fact259) (dec_false fact261) (dec_true fact264)
    (dec_true fact267) (dec_false fact269) (dec_true fact272) (dec_false fact275) (dec_false
    fact276) (dec_false fact279) (dec_false fact282) (dec_false fact283) (dec_false fact284)
    (dec_false fact285) (dec_false fact286) (dec_false fact287) (dec_false fact288) (dec_false
    fact289) (dec_false fact290) (dec_false fact291) (dec_false fact295) (dec_false fact296)
    (dec_false fact297) (dec_false fact299) (dec_false fact301) (dec_false fact303)

/-- Existence of the indicated topological profile. -/
theorem existsRow34 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1408 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.PseudoArcConstruction.Space)))),
    inferInstance, realises34⟩
-- 100000011010000000000000000000: wedge(mixed-ray, wedge(knaster-kuratowski-fan, warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness35 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))))) := ⟨fact306,
    fact307, fact308, fact309, fact310, fact311, fact312, fact314, fact316, fact317, fact319,
    fact321, fact323, fact325, fact327, fact329, fact334, fact335, fact336, fact337, fact338,
    fact339, fact340, fact341, fact342, fact343, fact344, fact345, fact346, fact347⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises35 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.WarsawCircle))) = (fun i ↦ (1409 :
    Nat).testBit i.val) :=
  Core.mk_realises 1409 (dec_true fact306) (dec_false fact307) (dec_false fact308) (dec_false
    fact309) (dec_false fact310) (dec_false fact311) (dec_false fact312) (dec_true fact314)
    (dec_true fact316) (dec_false fact317) (dec_true fact319) (dec_false fact321) (dec_false
    fact323) (dec_false fact325) (dec_false fact327) (dec_false fact329) (dec_false fact334)
    (dec_false fact335) (dec_false fact336) (dec_false fact337) (dec_false fact338) (dec_false
    fact339) (dec_false fact340) (dec_false fact341) (dec_false fact342) (dec_false fact343)
    (dec_false fact344) (dec_false fact345) (dec_false fact346) (dec_false fact347)

/-- Existence of the indicated topological profile. -/
theorem existsRow35 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1409 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.WarsawCircle))), inferInstance, realises35⟩
-- 000001100011000000000000000000: indiscrete-tail-blowup(uniform-cone(naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness42 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact349, fact350, fact353, fact354, fact355,
    fact356, fact357, fact359, fact361, fact363, fact364, fact351, fact352, fact366, fact368,
    fact369, fact370, fact371, fact372, fact373, fact374, fact375, fact376, fact377, fact380,
    fact381, fact382, fact384, fact386, fact388⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises42 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (3168 :
    Nat).testBit i.val) :=
  Core.mk_realises 3168 (dec_false fact349) (dec_false fact350) (dec_false fact353) (dec_false
    fact354) (dec_false fact355) (dec_true fact356) (dec_true fact357) (dec_false fact359)
    (dec_false fact361) (dec_false fact363) (dec_true fact364) (dec_true fact351) (dec_false
    fact352) (dec_false fact366) (dec_false fact368) (dec_false fact369) (dec_false fact370)
    (dec_false fact371) (dec_false fact372) (dec_false fact373) (dec_false fact374) (dec_false
    fact375) (dec_false fact376) (dec_false fact377) (dec_false fact380) (dec_false fact381)
    (dec_false fact382) (dec_false fact384) (dec_false fact386) (dec_false fact388)

/-- Existence of the indicated topological profile. -/
theorem existsRow42 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3168 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises42⟩
-- 000000011011000000000000000000: wedge( mixed-ray, indiscrete-loop-blowup( open-extension(
--   rationals)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness46 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ))))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))))) := ⟨fact391,
    fact393, fact398, fact400, fact402, fact403, fact405, fact407, fact409, fact411, fact413,
    fact415, fact417, fact419, fact421, fact423, fact426, fact427, fact429, fact431, fact433,
    fact435, fact437, fact439, fact441, fact443, fact445, fact446, fact447, fact448⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises46 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (ℚ)))) = (fun i ↦ (3456 : Nat).testBit i.val) :=
  Core.mk_realises 3456 (dec_false fact391) (dec_false fact393) (dec_false fact398) (dec_false
    fact400) (dec_false fact402) (dec_false fact403) (dec_false fact405) (dec_true fact407)
    (dec_true fact409) (dec_false fact411) (dec_true fact413) (dec_true fact415) (dec_false
    fact417) (dec_false fact419) (dec_false fact421) (dec_false fact423) (dec_false fact426)
    (dec_false fact427) (dec_false fact429) (dec_false fact431) (dec_false fact433) (dec_false
    fact435) (dec_false fact437) (dec_false fact439) (dec_false fact441) (dec_false fact443)
    (dec_false fact445) (dec_false fact446) (dec_false fact447) (dec_false fact448)

/-- Existence of the indicated topological profile. -/
theorem existsRow46 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3456 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (ℚ)))), inferInstance,
    realises46⟩
-- 100000011011000000000000000000: wedge( mixed-ray, wedge( open-extension( open-extension(
--   rationals)), long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness47 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))))) :=
    ⟨fact453, fact454, fact455, fact456, fact457, fact458, fact459, fact462, fact465, fact466,
    fact469, fact472, fact482, fact485, fact487, fact489, fact494, fact495, fact496, fact497,
    fact498, fact499, fact500, fact501, fact502, fact503, fact504, fact505, fact506, fact507⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises47 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (ℚ))) (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (3457 : Nat).testBit i.val) :=
  Core.mk_realises 3457 (dec_true fact453) (dec_false fact454) (dec_false fact455) (dec_false
    fact456) (dec_false fact457) (dec_false fact458) (dec_false fact459) (dec_true fact462)
    (dec_true fact465) (dec_false fact466) (dec_true fact469) (dec_true fact472) (dec_false
    fact482) (dec_false fact485) (dec_false fact487) (dec_false fact489) (dec_false fact494)
    (dec_false fact495) (dec_false fact496) (dec_false fact497) (dec_false fact498) (dec_false
    fact499) (dec_false fact500) (dec_false fact501) (dec_false fact502) (dec_false fact503)
    (dec_false fact504) (dec_false fact505) (dec_false fact506) (dec_false fact507)

/-- Existence of the indicated topological profile. -/
theorem existsRow47 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3457 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (ℚ))) (OnePoint TopologyByExample.OpenLongRay))),
    inferInstance, realises47⟩
-- 111111000011100000000000000000: uniform-cone(product(mysior-space, naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness57 : (T0Space (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T1Space (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T25Space (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact509, fact511, fact513, fact515, fact517,
    fact519, fact522, fact524, fact526, fact528, fact530, fact529, fact531, fact533, fact535,
    fact536, fact538, fact539, fact540, fact542, fact546, fact547, fact548, fact549, fact545,
    fact544, fact551, fact553, fact555, fact557⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises57 : Core.studyRow (TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (7231 : Nat).testBit i.val) :=
  Core.mk_realises 7231 (dec_true fact509) (dec_true fact511) (dec_true fact513) (dec_true fact515)
    (dec_true fact517) (dec_true fact519) (dec_false fact522) (dec_false fact524) (dec_false
    fact526) (dec_false fact528) (dec_true fact530) (dec_true fact529) (dec_true fact531)
    (dec_false fact533) (dec_false fact535) (dec_false fact536) (dec_false fact538) (dec_false
    fact539) (dec_false fact540) (dec_false fact542) (dec_false fact546) (dec_false fact547)
    (dec_false fact548) (dec_false fact549) (dec_false fact545) (dec_false fact544) (dec_false
    fact551) (dec_false fact553) (dec_false fact555) (dec_false fact557)

/-- Existence of the indicated topological profile. -/
theorem existsRow57 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7231 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises57⟩
-- 000001100011100000000000000000: indiscrete-loop-blowup(uniform-cone(naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness58 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact558, fact559, fact560, fact561, fact562,
    fact563, fact564, fact565, fact566, fact567, fact568, fact569, fact571, fact572, fact573,
    fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581, fact582, fact584,
    fact585, fact586, fact587, fact588, fact589⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises58 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (7264 :
    Nat).testBit i.val) :=
  Core.mk_realises 7264 (dec_false fact558) (dec_false fact559) (dec_false fact560) (dec_false
    fact561) (dec_false fact562) (dec_true fact563) (dec_true fact564) (dec_false fact565)
    (dec_false fact566) (dec_false fact567) (dec_true fact568) (dec_true fact569) (dec_true
    fact571) (dec_false fact572) (dec_false fact573) (dec_false fact574) (dec_false fact575)
    (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_false fact579) (dec_false
    fact580) (dec_false fact581) (dec_false fact582) (dec_false fact584) (dec_false fact585)
    (dec_false fact586) (dec_false fact587) (dec_false fact588) (dec_false fact589)

/-- Existence of the indicated topological profile. -/
theorem existsRow58 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7264 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises58⟩
-- 111111100011100000000000000000: uniform-cone(naturals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness59 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)))) := ⟨fact106,
    fact108, fact110, fact112, fact114, fact116, fact118, fact358, fact360, fact362, fact139,
    fact132, fact570, fact365, fact367, fact590, fact133, fact591, fact592, fact135, fact142,
    fact144, fact146, fact593, fact141, fact140, fact594, fact383, fact385, fact387⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises59 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.NaturalsContinuumPower)) = (fun i ↦ (7295 : Nat).testBit i.val) :=
  Core.mk_realises 7295 (dec_true fact106) (dec_true fact108) (dec_true fact110) (dec_true fact112)
    (dec_true fact114) (dec_true fact116) (dec_true fact118) (dec_false fact358) (dec_false
    fact360) (dec_false fact362) (dec_true fact139) (dec_true fact132) (dec_true fact570)
    (dec_false fact365) (dec_false fact367) (dec_false fact590) (dec_false fact133) (dec_false
    fact591) (dec_false fact592) (dec_false fact135) (dec_false fact142) (dec_false fact144)
    (dec_false fact146) (dec_false fact593) (dec_false fact141) (dec_false fact140) (dec_false
    fact594) (dec_false fact383) (dec_false fact385) (dec_false fact387)

/-- Existence of the indicated topological profile. -/
theorem existsRow59 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7295 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.NaturalsContinuumPower)), inferInstance,
    realises59⟩
-- 000000011011100000000000000000: wedge( mixed-ray, indiscrete-loop-blowup( open-extension(
--   product( warsaw-circle, indiscrete-reals))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness64 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))))) := ⟨fact597, fact599, fact604,
    fact606, fact608, fact609, fact611, fact613, fact615, fact617, fact619, fact621, fact623,
    fact625, fact627, fact629, fact632, fact633, fact635, fact637, fact639, fact641, fact643,
    fact645, fact647, fact649, fact651, fact652, fact653, fact654⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises64 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))) =
    (fun i ↦ (7552 : Nat).testBit i.val) :=
  Core.mk_realises 7552 (dec_false fact597) (dec_false fact599) (dec_false fact604) (dec_false
    fact606) (dec_false fact608) (dec_false fact609) (dec_false fact611) (dec_true fact613)
    (dec_true fact615) (dec_false fact617) (dec_true fact619) (dec_true fact621) (dec_true fact623)
    (dec_false fact625) (dec_false fact627) (dec_false fact629) (dec_false fact632) (dec_false
    fact633) (dec_false fact635) (dec_false fact637) (dec_false fact639) (dec_false fact641)
    (dec_false fact643) (dec_false fact645) (dec_false fact647) (dec_false fact649) (dec_false
    fact651) (dec_false fact652) (dec_false fact653) (dec_false fact654)

/-- Existence of the indicated topological profile. -/
theorem existsRow64 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7552 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))))), inferInstance, realises64⟩
-- 100000011011100000000000000000: wedge( mixed-ray, wedge( open-extension( warsaw-circle),
--   long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness65 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))))) := ⟨fact657,
    fact658, fact659, fact660, fact661, fact662, fact663, fact665, fact667, fact668, fact670,
    fact672, fact674, fact676, fact678, fact680, fact683, fact684, fact685, fact686, fact687,
    fact688, fact689, fact690, fact691, fact692, fact693, fact694, fact695, fact696⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises65 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)) (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (7553 : Nat).testBit i.val) :=
  Core.mk_realises 7553 (dec_true fact657) (dec_false fact658) (dec_false fact659) (dec_false
    fact660) (dec_false fact661) (dec_false fact662) (dec_false fact663) (dec_true fact665)
    (dec_true fact667) (dec_false fact668) (dec_true fact670) (dec_true fact672) (dec_true fact674)
    (dec_false fact676) (dec_false fact678) (dec_false fact680) (dec_false fact683) (dec_false
    fact684) (dec_false fact685) (dec_false fact686) (dec_false fact687) (dec_false fact688)
    (dec_false fact689) (dec_false fact690) (dec_false fact691) (dec_false fact692) (dec_false
    fact693) (dec_false fact694) (dec_false fact695) (dec_false fact696)

/-- Existence of the indicated topological profile. -/
theorem existsRow65 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7553 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises65⟩
-- 000000011011010000000000000000: wedge( mixed-ray, indiscrete-tail-blowup( open-extension(
--   product( long-circle, indiscrete-pair))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness114 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤)))))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤)))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) := ⟨fact700, fact702, fact711,
    fact713, fact715, fact716, fact719, fact722, fact726, fact729, fact732, fact735, fact737,
    fact741, fact745, fact747, fact750, fact751, fact753, fact755, fact757, fact759, fact761,
    fact763, fact765, fact767, fact769, fact770, fact771, fact772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises114 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))) = (fun i ↦ (11648 : Nat).testBit i.val) :=
  Core.mk_realises 11648 (dec_false fact700) (dec_false fact702) (dec_false fact711) (dec_false
    fact713) (dec_false fact715) (dec_false fact716) (dec_false fact719) (dec_true fact722)
    (dec_true fact726) (dec_false fact729) (dec_true fact732) (dec_true fact735) (dec_false
    fact737) (dec_true fact741) (dec_false fact745) (dec_false fact747) (dec_false fact750)
    (dec_false fact751) (dec_false fact753) (dec_false fact755) (dec_false fact757) (dec_false
    fact759) (dec_false fact761) (dec_false fact763) (dec_false fact765) (dec_false fact767)
    (dec_false fact769) (dec_false fact770) (dec_false fact771) (dec_false fact772)

/-- Existence of the indicated topological profile. -/
theorem existsRow114 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11648
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))), inferInstance, realises114⟩
-- 000000011011110000000000000000: wedge( mixed-ray, indiscrete-loop-blowup( open-extension(
--   product( long-circle, indiscrete-pair))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness132 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤)))))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤)))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤)))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))))) := ⟨fact775, fact777, fact781,
    fact783, fact785, fact786, fact788, fact790, fact792, fact794, fact796, fact798, fact803,
    fact805, fact807, fact809, fact812, fact813, fact815, fact817, fact819, fact821, fact823,
    fact825, fact827, fact829, fact831, fact832, fact833, fact834⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises132 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology Bool
    ⊤))))) = (fun i ↦ (15744 : Nat).testBit i.val) :=
  Core.mk_realises 15744 (dec_false fact775) (dec_false fact777) (dec_false fact781) (dec_false
    fact783) (dec_false fact785) (dec_false fact786) (dec_false fact788) (dec_true fact790)
    (dec_true fact792) (dec_false fact794) (dec_true fact796) (dec_true fact798) (dec_true fact803)
    (dec_true fact805) (dec_false fact807) (dec_false fact809) (dec_false fact812) (dec_false
    fact813) (dec_false fact815) (dec_false fact817) (dec_false fact819) (dec_false fact821)
    (dec_false fact823) (dec_false fact825) (dec_false fact827) (dec_false fact829) (dec_false
    fact831) (dec_false fact832) (dec_false fact833) (dec_false fact834)

/-- Existence of the indicated topological profile. -/
theorem existsRow132 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15744
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology Bool ⊤))))), inferInstance, realises132⟩
-- 100000011011110000000000000000: wedge(mixed-ray, wedge(open-extension(long-circle), long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness133 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))))) := ⟨fact837,
    fact838, fact839, fact840, fact841, fact842, fact843, fact845, fact847, fact848, fact850,
    fact852, fact854, fact856, fact858, fact860, fact864, fact865, fact866, fact867, fact868,
    fact869, fact870, fact871, fact872, fact873, fact874, fact875, fact876, fact877⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises133 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)) (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (15745 : Nat).testBit i.val) :=
  Core.mk_realises 15745 (dec_true fact837) (dec_false fact838) (dec_false fact839) (dec_false
    fact840) (dec_false fact841) (dec_false fact842) (dec_false fact843) (dec_true fact845)
    (dec_true fact847) (dec_false fact848) (dec_true fact850) (dec_true fact852) (dec_true fact854)
    (dec_true fact856) (dec_false fact858) (dec_false fact860) (dec_false fact864) (dec_false
    fact865) (dec_false fact866) (dec_false fact867) (dec_false fact868) (dec_false fact869)
    (dec_false fact870) (dec_false fact871) (dec_false fact872) (dec_false fact873) (dec_false
    fact874) (dec_false fact875) (dec_false fact876) (dec_false fact877)

/-- Existence of the indicated topological profile. -/
theorem existsRow133 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15745
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises133⟩
-- 000000011011111100000000000000: wedge( mixed-ray, wedge( open-extension( countable-power(
--   double-pointed-reals)), long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness206 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))))) := ⟨fact878, fact879, fact880, fact881, fact882,
    fact883, fact884, fact885, fact886, fact887, fact888, fact889, fact890, fact894, fact898,
    fact902, fact908, fact909, fact910, fact911, fact912, fact913, fact914, fact915, fact916,
    fact917, fact918, fact919, fact920, fact921⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises206 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology Bool ⊤)))
    (TopologyByExample.LongLine))) = (fun i ↦ (64896 : Nat).testBit i.val) :=
  Core.mk_realises 64896 (dec_false fact878) (dec_false fact879) (dec_false fact880) (dec_false
    fact881) (dec_false fact882) (dec_false fact883) (dec_false fact884) (dec_true fact885)
    (dec_true fact886) (dec_false fact887) (dec_true fact888) (dec_true fact889) (dec_true fact890)
    (dec_true fact894) (dec_true fact898) (dec_true fact902) (dec_false fact908) (dec_false
    fact909) (dec_false fact910) (dec_false fact911) (dec_false fact912) (dec_false fact913)
    (dec_false fact914) (dec_false fact915) (dec_false fact916) (dec_false fact917) (dec_false
    fact918) (dec_false fact919) (dec_false fact920) (dec_false fact921)

/-- Existence of the indicated topological profile. -/
theorem existsRow206 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64896
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ → (ℝ × WithTopology
    Bool ⊤))) (TopologyByExample.LongLine))), inferInstance, realises206⟩
-- 100000011011111100000000000000: mixed-ray

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness207 : (T0Space TopologyByExample.MixedRay) ∧ (¬(T1Space
    TopologyByExample.MixedRay)) ∧ (¬(T2Space TopologyByExample.MixedRay)) ∧ (¬(T25Space
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.MixedRay)) ∧ (¬(RegularSpace TopologyByExample.MixedRay)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.MixedRay)) ∧ (NormalSpace
    TopologyByExample.MixedRay) ∧ (CompletelyNormalSpace TopologyByExample.MixedRay) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.MixedRay)) ∧ (PreconnectedSpace
    TopologyByExample.MixedRay) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.MixedRay) ∧ (TopologyByExample.ArcConnectedSpace TopologyByExample.MixedRay)
    ∧ (LocallyConnectedSpace TopologyByExample.MixedRay) ∧ (LocallyPathConnectedSpace
    TopologyByExample.MixedRay) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.MixedRay) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.MixedRay)) ∧ (¬(TotallyDisconnectedSpace TopologyByExample.MixedRay)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.MixedRay)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.ScatteredSpace TopologyByExample.MixedRay))
    ∧ (¬(DiscreteTopology TopologyByExample.MixedRay)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.MixedRay)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.MixedRay)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.MixedRay)) ∧ (¬(CompactSpace TopologyByExample.MixedRay)) ∧
    (¬(ParacompactSpace TopologyByExample.MixedRay)) := ⟨Shared03.fact565, Shared03.fact560,
    Shared03.fact561, Shared03.fact572, Shared03.fact573, Shared03.fact567, Shared03.fact568,
    Shared03.fact578, Shared03.fact564, Shared03.fact580, Shared03.fact570, Shared03.fact569,
    Shared03.fact555, Shared03.fact577, Shared03.fact576, Shared03.fact575, fact922, fact923,
    Shared03.fact583, Shared03.fact585, Shared03.fact584, Shared03.fact586, Shared03.fact587,
    Shared03.fact581, Shared03.fact571, Shared03.fact562, Shared03.fact563, Shared03.fact556,
    Shared03.fact559, Shared03.fact579⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises207 : Core.studyRow (TopologyByExample.MixedRay) = (fun i ↦ (64897 : Nat).testBit
    i.val) :=
  Core.mk_realises 64897 (dec_true Shared03.fact565) (dec_false Shared03.fact560) (dec_false
    Shared03.fact561) (dec_false Shared03.fact572) (dec_false Shared03.fact573) (dec_false
    Shared03.fact567) (dec_false Shared03.fact568) (dec_true Shared03.fact578) (dec_true
    Shared03.fact564) (dec_false Shared03.fact580) (dec_true Shared03.fact570) (dec_true
    Shared03.fact569) (dec_true Shared03.fact555) (dec_true Shared03.fact577) (dec_true
    Shared03.fact576) (dec_true Shared03.fact575) (dec_false fact922) (dec_false fact923)
    (dec_false Shared03.fact583) (dec_false Shared03.fact585) (dec_false Shared03.fact584)
    (dec_false Shared03.fact586) (dec_false Shared03.fact587) (dec_false Shared03.fact581)
    (dec_false Shared03.fact571) (dec_false Shared03.fact562) (dec_false Shared03.fact563)
    (dec_false Shared03.fact556) (dec_false Shared03.fact559) (dec_false Shared03.fact579)

/-- Existence of the indicated topological profile. -/
theorem existsRow207 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64897
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.MixedRay), inferInstance, realises207⟩
-- 000000011011011000100000000000: nested-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness271 : (¬(T0Space (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(T1Space
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(T2Space (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) ∧ (¬(T25Space (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) ∧ (¬(RegularSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (NormalSpace
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧ (CompletelyNormalSpace (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤)) ∧ (¬(PerfectlyNormalSpace (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (PreconnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧
    (TopologyByExample.PathPreconnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.ArcConnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (LocallyConnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧
    (LocallyPathConnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    ∧ (¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.HasDispersionPoint (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.StronglyConnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) ∧ (¬(TotallyDisconnectedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TotallySeparatedSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(ZeroDimensionalSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(DiscreteTopology (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (¬(CompactSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (¬(ParacompactSpace (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) := ⟨Shared03.fact652,
    Shared03.fact654, Shared03.fact655, Shared03.fact664, Shared03.fact626, Shared03.fact647,
    Shared03.fact611, Shared03.fact640, Shared03.fact604, Shared03.fact646, Shared03.fact616,
    Shared03.fact644, fact924, Shared03.fact632, Shared03.fact633, Shared03.fact627, fact925,
    fact926, Shared03.fact650, Shared03.fact660, Shared03.fact658, Shared03.fact662,
    Shared03.fact666, Shared03.fact648, Shared03.fact622, Shared03.fact638, Shared03.fact601,
    Shared03.fact618, Shared03.fact594, Shared03.fact643⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises271 : Core.studyRow (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤) = (fun i ↦
    (290176 : Nat).testBit i.val) :=
  Core.mk_realises 290176 (dec_false Shared03.fact652) (dec_false Shared03.fact654) (dec_false
    Shared03.fact655) (dec_false Shared03.fact664) (dec_false Shared03.fact626) (dec_false
    Shared03.fact647) (dec_false Shared03.fact611) (dec_true Shared03.fact640) (dec_true
    Shared03.fact604) (dec_false Shared03.fact646) (dec_true Shared03.fact616) (dec_true
    Shared03.fact644) (dec_false fact924) (dec_true Shared03.fact632) (dec_true Shared03.fact633)
    (dec_false Shared03.fact627) (dec_false fact925) (dec_false fact926) (dec_true
    Shared03.fact650) (dec_false Shared03.fact660) (dec_false Shared03.fact658) (dec_false
    Shared03.fact662) (dec_false Shared03.fact666) (dec_false Shared03.fact648) (dec_false
    Shared03.fact622) (dec_false Shared03.fact638) (dec_false Shared03.fact601) (dec_false
    Shared03.fact618) (dec_false Shared03.fact594) (dec_false Shared03.fact643)

/-- Existence of the indicated topological profile. -/
theorem existsRow271 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (290176
    : Nat).testBit i.val) :=
  ⟨(Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤), inferInstance, realises271⟩
-- 111111100000000000010000000000: wedge( naturals-continuum-power, pathless-cone(
--   naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness303 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact927, fact928, fact929, fact930, fact931,
    fact932, fact933, fact934, fact935, fact936, fact937, fact938, fact939, fact940, fact941,
    fact942, fact943, fact944, fact946, fact947, fact948, fact949, fact950, fact951, fact952,
    fact953, fact954, fact955, fact956, fact957⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises303 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.NaturalsContinuumPower) (TopologyByExample.PathlessCone
    (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (524415 : Nat).testBit i.val) :=
  Core.mk_realises 524415 (dec_true fact927) (dec_true fact928) (dec_true fact929) (dec_true
    fact930) (dec_true fact931) (dec_true fact932) (dec_true fact933) (dec_false fact934)
    (dec_false fact935) (dec_false fact936) (dec_false fact937) (dec_false fact938) (dec_false
    fact939) (dec_false fact940) (dec_false fact941) (dec_false fact942) (dec_false fact943)
    (dec_false fact944) (dec_false fact946) (dec_true fact947) (dec_false fact948) (dec_false
    fact949) (dec_false fact950) (dec_false fact951) (dec_false fact952) (dec_false fact953)
    (dec_false fact954) (dec_false fact955) (dec_false fact956) (dec_false fact957)

/-- Existence of the indicated topological profile. -/
theorem existsRow303 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524415
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.NaturalsContinuumPower)
    (TopologyByExample.PathlessCone (TopologyByExample.NaturalsContinuumPower))), inferInstance,
    realises303⟩
-- 111000000010000000010000000000: pathless-cone(sum(misra-e0, solomon-scattered))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness307 : (T0Space (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (T1Space (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧ (T2Space
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(T25Space (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧ (¬(RegularSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))))) ∧ (¬(ParacompactSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))) := ⟨fact959, fact961,
    fact963, fact965, fact967, fact969, fact971, fact973, fact975, fact977, fact978, fact985,
    fact986, fact988, fact989, fact990, fact983, fact991, fact994, fact981, fact998, fact999,
    fact1000, fact1001, fact997, fact1002, fact1003, fact1005, fact1006, fact1008⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises307 : Core.studyRow (TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))) = (fun i ↦ (525319 : Nat).testBit i.val) :=
  Core.mk_realises 525319 (dec_true fact959) (dec_true fact961) (dec_true fact963) (dec_false
    fact965) (dec_false fact967) (dec_false fact969) (dec_false fact971) (dec_false fact973)
    (dec_false fact975) (dec_false fact977) (dec_true fact978) (dec_false fact985) (dec_false
    fact986) (dec_false fact988) (dec_false fact989) (dec_false fact990) (dec_false fact983)
    (dec_false fact991) (dec_false fact994) (dec_true fact981) (dec_false fact998) (dec_false
    fact999) (dec_false fact1000) (dec_false fact1001) (dec_false fact997) (dec_false fact1002)
    (dec_false fact1003) (dec_false fact1005) (dec_false fact1006) (dec_false fact1008)

/-- Existence of the indicated topological profile. -/
theorem existsRow307 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525319
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))), inferInstance, realises307⟩
-- 111110000010000000010000000000: pathless-cone( product( irregular-lattice,
--   naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness309 : (T0Space (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (T1Space (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (T25Space (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(RegularSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice)
    × (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(NormalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice)
    × (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompactSpace (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact1010, fact1012, fact1014, fact1016,
    fact1018, fact1021, fact1023, fact1025, fact1027, fact1029, fact1030, fact1036, fact1037,
    fact1039, fact1040, fact1041, fact1034, fact1042, fact1045, fact1032, fact1049, fact1050,
    fact1051, fact1052, fact1048, fact1053, fact1054, fact1056, fact1057, fact1059⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises309 : Core.studyRow (TopologyByExample.PathlessCone
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦
    (525343 : Nat).testBit i.val) :=
  Core.mk_realises 525343 (dec_true fact1010) (dec_true fact1012) (dec_true fact1014) (dec_true
    fact1016) (dec_true fact1018) (dec_false fact1021) (dec_false fact1023) (dec_false fact1025)
    (dec_false fact1027) (dec_false fact1029) (dec_true fact1030) (dec_false fact1036) (dec_false
    fact1037) (dec_false fact1039) (dec_false fact1040) (dec_false fact1041) (dec_false fact1034)
    (dec_false fact1042) (dec_false fact1045) (dec_true fact1032) (dec_false fact1049) (dec_false
    fact1050) (dec_false fact1051) (dec_false fact1052) (dec_false fact1048) (dec_false fact1053)
    (dec_false fact1054) (dec_false fact1056) (dec_false fact1057) (dec_false fact1059)

/-- Existence of the indicated topological profile. -/
theorem existsRow309 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525343
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises309⟩
-- 111111000010000000010000000000: pathless-cone(product(mysior-space, naturals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness311 : (T0Space (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T1Space (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧ (T2Space
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (T25Space (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))) := ⟨fact1060, fact1061, fact1062, fact1063,
    fact1064, fact1065, fact1066, fact1068, fact1069, fact1070, fact1071, fact1076, fact1077,
    fact1078, fact1079, fact1080, fact1074, fact1081, fact1084, fact1073, fact1087, fact1088,
    fact1089, fact1090, fact1086, fact1091, fact1092, fact1093, fact1094, fact1095⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises311 : Core.studyRow (TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) = (fun i ↦ (525375 : Nat).testBit i.val) :=
  Core.mk_realises 525375 (dec_true fact1060) (dec_true fact1061) (dec_true fact1062) (dec_true
    fact1063) (dec_true fact1064) (dec_true fact1065) (dec_false fact1066) (dec_false fact1068)
    (dec_false fact1069) (dec_false fact1070) (dec_true fact1071) (dec_false fact1076) (dec_false
    fact1077) (dec_false fact1078) (dec_false fact1079) (dec_false fact1080) (dec_false fact1074)
    (dec_false fact1081) (dec_false fact1084) (dec_true fact1073) (dec_false fact1087) (dec_false
    fact1088) (dec_false fact1089) (dec_false fact1090) (dec_false fact1086) (dec_false fact1091)
    (dec_false fact1092) (dec_false fact1093) (dec_false fact1094) (dec_false fact1095)

/-- Existence of the indicated topological profile. -/
theorem existsRow311 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525375
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))), inferInstance, realises311⟩
-- 111000000000000000011000000000: sum(misra-e0, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness369 : (T0Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(T25Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.MisraE0)
    ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)))) := ⟨fact1096, fact1097, fact1098, fact1099, fact1100,
    fact1101, fact1102, fact1103, fact1104, fact1105, fact1107, fact1108, fact1109, fact1110,
    fact1111, fact1113, fact1114, fact1115, fact1116, fact1117, fact1118, fact1119, fact1120,
    fact1121, fact1122, fact1123, fact1124, fact1125, fact1126, fact1127⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises369 : Core.studyRow ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (1572871 : Nat).testBit i.val) :=
  Core.mk_realises 1572871 (dec_true fact1096) (dec_true fact1097) (dec_true fact1098) (dec_false
    fact1099) (dec_false fact1100) (dec_false fact1101) (dec_false fact1102) (dec_false fact1103)
    (dec_false fact1104) (dec_false fact1105) (dec_false fact1107) (dec_false fact1108) (dec_false
    fact1109) (dec_false fact1110) (dec_false fact1111) (dec_false fact1113) (dec_false fact1114)
    (dec_false fact1115) (dec_false fact1116) (dec_true fact1117) (dec_true fact1118) (dec_false
    fact1119) (dec_false fact1120) (dec_false fact1121) (dec_false fact1122) (dec_false fact1123)
    (dec_false fact1124) (dec_false fact1125) (dec_false fact1126) (dec_false fact1127)

/-- Existence of the indicated topological profile. -/
theorem existsRow369 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572871 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MisraE0) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises369⟩
-- 000001100000000000000010000000: sum(indiscrete-pair, naturals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness382 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧ (CompletelyRegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧ (¬(NormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower))))
    ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TotallySeparatedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧ (ZeroDimensionalSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)))) := ⟨fact1128, fact1129, fact1130, fact1131,
    fact1132, fact1133, fact1134, fact1135, fact1136, fact1137, fact1138, fact1139, fact1140,
    fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148, fact1149,
    fact1150, fact1151, fact1152, fact1153, fact1154, fact1155, fact1156, fact1157⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises382 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.NaturalsContinuumPower)) = (fun i ↦ (4194400 : Nat).testBit i.val) :=
  Core.mk_realises 4194400 (dec_false fact1128) (dec_false fact1129) (dec_false fact1130)
    (dec_false fact1131) (dec_false fact1132) (dec_true fact1133) (dec_true fact1134) (dec_false
    fact1135) (dec_false fact1136) (dec_false fact1137) (dec_false fact1138) (dec_false fact1139)
    (dec_false fact1140) (dec_false fact1141) (dec_false fact1142) (dec_false fact1143) (dec_false
    fact1144) (dec_false fact1145) (dec_false fact1146) (dec_false fact1147) (dec_false fact1148)
    (dec_false fact1149) (dec_true fact1150) (dec_false fact1151) (dec_false fact1152) (dec_false
    fact1153) (dec_false fact1154) (dec_false fact1155) (dec_false fact1156) (dec_false fact1157)

/-- Existence of the indicated topological profile. -/
theorem existsRow382 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (4194400 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.NaturalsContinuumPower)), inferInstance, realises382⟩
-- 111111100000000000011110000000: naturals-continuum-power

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness385 : (T0Space TopologyByExample.NaturalsContinuumPower) ∧ (T1Space
    TopologyByExample.NaturalsContinuumPower) ∧ (T2Space TopologyByExample.NaturalsContinuumPower)
    ∧ (T25Space TopologyByExample.NaturalsContinuumPower) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.NaturalsContinuumPower) ∧
    (RegularSpace TopologyByExample.NaturalsContinuumPower) ∧ (CompletelyRegularSpace
    TopologyByExample.NaturalsContinuumPower) ∧ (¬(NormalSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(PreconnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.NaturalsContinuumPower) ∧ (TotallyDisconnectedSpace
    TopologyByExample.NaturalsContinuumPower) ∧ (TotallySeparatedSpace
    TopologyByExample.NaturalsContinuumPower) ∧ (ZeroDimensionalSpace
    TopologyByExample.NaturalsContinuumPower) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(DiscreteTopology
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(CompactSpace
    TopologyByExample.NaturalsContinuumPower)) ∧ (¬(ParacompactSpace
    TopologyByExample.NaturalsContinuumPower)) := ⟨Shared02.fact665, Shared02.fact664,
    Shared02.fact663, Shared02.fact677, Shared02.fact666, Shared02.fact670, Shared02.fact658,
    Shared02.fact655, Shared02.fact656, Shared02.fact669, fact78, fact80, fact82, fact85, fact87,
    fact129, fact1158, fact1159, fact945, Shared02.fact676, Shared02.fact675, Shared02.fact674,
    Shared02.fact657, Shared02.fact673, Shared02.fact662, Shared02.fact652, Shared02.fact653,
    Shared02.fact659, fact103, Shared02.fact668⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises385 : Core.studyRow (TopologyByExample.NaturalsContinuumPower) = (fun i ↦ (7864447
    : Nat).testBit i.val) :=
  Core.mk_realises 7864447 (dec_true Shared02.fact665) (dec_true Shared02.fact664) (dec_true
    Shared02.fact663) (dec_true Shared02.fact677) (dec_true Shared02.fact666) (dec_true
    Shared02.fact670) (dec_true Shared02.fact658) (dec_false Shared02.fact655) (dec_false
    Shared02.fact656) (dec_false Shared02.fact669) (dec_false fact78) (dec_false fact80) (dec_false
    fact82) (dec_false fact85) (dec_false fact87) (dec_false fact129) (dec_false fact1158)
    (dec_false fact1159) (dec_false fact945) (dec_true Shared02.fact676) (dec_true
    Shared02.fact675) (dec_true Shared02.fact674) (dec_true Shared02.fact657) (dec_false
    Shared02.fact673) (dec_false Shared02.fact662) (dec_false Shared02.fact652) (dec_false
    Shared02.fact653) (dec_false Shared02.fact659) (dec_false fact103) (dec_false Shared02.fact668)

/-- Existence of the indicated topological profile. -/
theorem existsRow385 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (7864447 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.NaturalsContinuumPower), inferInstance, realises385⟩
-- 111000000000000000011001000000: sum(misra-e0, solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness411 : (T0Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T1Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T2Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(T25Space ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(RegularSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.MisraE0)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.MisraE0)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ParacompactSpace ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)))) := ⟨fact958, fact960, fact962, fact964, fact966,
    fact968, fact970, fact1160, fact974, fact976, fact1162, fact1163, fact1164, fact987, fact1165,
    fact1166, fact1167, fact1168, fact1169, fact980, fact1170, fact1171, fact1172, fact1173,
    fact1174, fact1175, fact1176, fact1004, fact995, fact1007⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises411 : Core.studyRow ((TopologyByExample.MisraE0) ⊕
    (TopologyByExample.SolomonScattered)) = (fun i ↦ (9961479 : Nat).testBit i.val) :=
  Core.mk_realises 9961479 (dec_true fact958) (dec_true fact960) (dec_true fact962) (dec_false
    fact964) (dec_false fact966) (dec_false fact968) (dec_false fact970) (dec_false fact1160)
    (dec_false fact974) (dec_false fact976) (dec_false fact1162) (dec_false fact1163) (dec_false
    fact1164) (dec_false fact987) (dec_false fact1165) (dec_false fact1166) (dec_false fact1167)
    (dec_false fact1168) (dec_false fact1169) (dec_true fact980) (dec_true fact1170) (dec_false
    fact1171) (dec_false fact1172) (dec_true fact1173) (dec_false fact1174) (dec_false fact1175)
    (dec_false fact1176) (dec_false fact1004) (dec_false fact995) (dec_false fact1007)

/-- Existence of the indicated topological profile. -/
theorem existsRow411 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961479 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MisraE0) ⊕ (TopologyByExample.SolomonScattered)), inferInstance, realises411⟩
-- 000001000000000000000000000100: indiscrete-loop-blowup(mysior-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness431 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))))
    ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))))
    ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))))
    ∧ (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)))) := ⟨fact1178, fact1179,
    fact1180, fact1181, fact1182, fact1183, fact1184, fact1185, fact1186, fact1187, fact1188,
    fact1189, fact1191, fact1192, fact1193, fact1194, fact1195, fact1196, fact1197, fact1198,
    fact1199, fact1200, fact1201, fact1202, fact1204, fact1205, fact1206, fact1207, fact1208,
    fact1209⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises431 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Mysior)) = (fun i ↦ (134217760 : Nat).testBit i.val) :=
  Core.mk_realises 134217760 (dec_false fact1178) (dec_false fact1179) (dec_false fact1180)
    (dec_false fact1181) (dec_false fact1182) (dec_true fact1183) (dec_false fact1184) (dec_false
    fact1185) (dec_false fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false fact1189)
    (dec_false fact1191) (dec_false fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false
    fact1195) (dec_false fact1196) (dec_false fact1197) (dec_false fact1198) (dec_false fact1199)
    (dec_false fact1200) (dec_false fact1201) (dec_false fact1202) (dec_false fact1204) (dec_false
    fact1205) (dec_false fact1206) (dec_true fact1207) (dec_false fact1208) (dec_false fact1209)

/-- Existence of the indicated topological profile. -/
theorem existsRow431 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217760 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Mysior)), inferInstance, realises431⟩
-- 111111000000000000000000000100: sum(mysior-space, uniform-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness433 : (T0Space ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (T1Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (T2Space
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (T25Space ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (RegularSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) := ⟨fact1211, fact1213, fact1215, fact1217, fact1219, fact1221,
    fact1222, fact1223, fact1224, fact1225, fact1227, fact1228, fact1229, fact1230, fact1231,
    fact1232, fact1233, fact1239, fact1240, fact1238, fact1245, fact1247, fact1248, fact1250,
    fact1251, fact1252, fact1253, fact1255, fact1256, fact1257⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises433 : Core.studyRow ((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))) = (fun i ↦ (134217791 : Nat).testBit i.val) :=
  Core.mk_realises 134217791 (dec_true fact1211) (dec_true fact1213) (dec_true fact1215) (dec_true
    fact1217) (dec_true fact1219) (dec_true fact1221) (dec_false fact1222) (dec_false fact1223)
    (dec_false fact1224) (dec_false fact1225) (dec_false fact1227) (dec_false fact1228) (dec_false
    fact1229) (dec_false fact1230) (dec_false fact1231) (dec_false fact1232) (dec_false fact1233)
    (dec_false fact1239) (dec_false fact1240) (dec_false fact1238) (dec_false fact1245) (dec_false
    fact1247) (dec_false fact1248) (dec_false fact1250) (dec_false fact1251) (dec_false fact1252)
    (dec_false fact1253) (dec_true fact1255) (dec_false fact1256) (dec_false fact1257)

/-- Existence of the indicated topological profile. -/
theorem existsRow433 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217791 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.UniformCone (TopologyByExample.Mysior))),
    inferInstance, realises433⟩
-- 000001100000000000000000000100: indiscrete-loop-blowup(mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness434 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)))) := ⟨fact1260,
    fact1261, fact1262, fact1263, fact1264, fact1265, fact1266, fact1267, fact1268, fact1269,
    fact1271, fact1273, fact1276, fact1277, fact1278, fact1279, fact1280, fact1281, fact1282,
    fact1283, fact1284, fact1285, fact1286, fact1287, fact1288, fact1289, fact1290, fact1291,
    fact1292, fact1293⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises434 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.MADPsiSpace)) = (fun i ↦ (134217824 : Nat).testBit i.val) :=
  Core.mk_realises 134217824 (dec_false fact1260) (dec_false fact1261) (dec_false fact1262)
    (dec_false fact1263) (dec_false fact1264) (dec_true fact1265) (dec_true fact1266) (dec_false
    fact1267) (dec_false fact1268) (dec_false fact1269) (dec_false fact1271) (dec_false fact1273)
    (dec_false fact1276) (dec_false fact1277) (dec_false fact1278) (dec_false fact1279) (dec_false
    fact1280) (dec_false fact1281) (dec_false fact1282) (dec_false fact1283) (dec_false fact1284)
    (dec_false fact1285) (dec_false fact1286) (dec_false fact1287) (dec_false fact1288) (dec_false
    fact1289) (dec_false fact1290) (dec_true fact1291) (dec_false fact1292) (dec_false fact1293)

/-- Existence of the indicated topological profile. -/
theorem existsRow434 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217824 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.MADPsiSpace)), inferInstance,
    realises434⟩
-- 111111100000000000000000000100: sum(unit-interval, mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness435 : (T0Space ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (T1Space
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval)
    ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallySeparatedSpace ((unitInterval)
    ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.MADPsiSpace)))) := ⟨fact1294, fact1295, fact1296, fact1297, fact1298,
    fact1299, fact1300, fact1301, fact1302, fact1303, fact1305, fact1306, fact1307, fact1308,
    fact1309, fact1310, fact1311, fact1313, fact1314, fact1312, fact1315, fact1316, fact1317,
    fact1318, fact1319, fact1320, fact1321, fact1322, fact1323, fact1324⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises435 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)) = (fun i ↦
    (134217855 : Nat).testBit i.val) :=
  Core.mk_realises 134217855 (dec_true fact1294) (dec_true fact1295) (dec_true fact1296) (dec_true
    fact1297) (dec_true fact1298) (dec_true fact1299) (dec_true fact1300) (dec_false fact1301)
    (dec_false fact1302) (dec_false fact1303) (dec_false fact1305) (dec_false fact1306) (dec_false
    fact1307) (dec_false fact1308) (dec_false fact1309) (dec_false fact1310) (dec_false fact1311)
    (dec_false fact1313) (dec_false fact1314) (dec_false fact1312) (dec_false fact1315) (dec_false
    fact1316) (dec_false fact1317) (dec_false fact1318) (dec_false fact1319) (dec_false fact1320)
    (dec_false fact1321) (dec_true fact1322) (dec_false fact1323) (dec_false fact1324)

/-- Existence of the indicated topological profile. -/
theorem existsRow435 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217855 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.MADPsiSpace)), inferInstance, realises435⟩
-- 000001000010000000000000000100: indiscrete-loop-blowup(pathless-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness452 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) := ⟨fact1325, fact1326,
    fact1327, fact1328, fact1329, fact1330, fact1331, fact1332, fact1333, fact1334, fact1335,
    fact1336, fact1337, fact1338, fact1339, fact1340, fact1341, fact1342, fact1343, fact1344,
    fact1345, fact1346, fact1347, fact1348, fact1350, fact1351, fact1352, fact1354, fact1355,
    fact1356⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises452 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) = (fun i ↦ (134218784 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218784 (dec_false fact1325) (dec_false fact1326) (dec_false fact1327)
    (dec_false fact1328) (dec_false fact1329) (dec_true fact1330) (dec_false fact1331) (dec_false
    fact1332) (dec_false fact1333) (dec_false fact1334) (dec_true fact1335) (dec_false fact1336)
    (dec_false fact1337) (dec_false fact1338) (dec_false fact1339) (dec_false fact1340) (dec_false
    fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false fact1344) (dec_false fact1345)
    (dec_false fact1346) (dec_false fact1347) (dec_false fact1348) (dec_false fact1350) (dec_false
    fact1351) (dec_false fact1352) (dec_true fact1354) (dec_false fact1355) (dec_false fact1356)

/-- Existence of the indicated topological profile. -/
theorem existsRow452 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218784 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))), inferInstance, realises452⟩
-- 111111000010000000000000000100: wedge(unit-interval, pathless-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness454 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) := ⟨fact1357, fact1358,
    fact1359, fact1360, fact1361, fact1362, fact1363, fact1364, fact1365, fact1366, fact1367,
    fact1368, fact1369, fact1370, fact1371, fact1372, fact1374, fact1375, fact1376, fact1373,
    fact1377, fact1378, fact1379, fact1380, fact1381, fact1382, fact1383, fact1384, fact1385,
    fact1386⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises454 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) = (fun i ↦ (134218815 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218815 (dec_true fact1357) (dec_true fact1358) (dec_true fact1359) (dec_true
    fact1360) (dec_true fact1361) (dec_true fact1362) (dec_false fact1363) (dec_false fact1364)
    (dec_false fact1365) (dec_false fact1366) (dec_true fact1367) (dec_false fact1368) (dec_false
    fact1369) (dec_false fact1370) (dec_false fact1371) (dec_false fact1372) (dec_false fact1374)
    (dec_false fact1375) (dec_false fact1376) (dec_false fact1373) (dec_false fact1377) (dec_false
    fact1378) (dec_false fact1379) (dec_false fact1380) (dec_false fact1381) (dec_false fact1382)
    (dec_false fact1383) (dec_true fact1384) (dec_false fact1385) (dec_false fact1386)

/-- Existence of the indicated topological profile. -/
theorem existsRow454 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218815 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))), inferInstance, realises454⟩
-- 000001100011000000000000000100: indiscrete-tail-blowup(uniform-cone(mad-psi-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness471 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))))) := ⟨fact1388, fact1389, fact1393, fact1394, fact1395,
    fact1397, fact1399, fact1401, fact1403, fact1405, fact1407, fact1391, fact1392, fact1409,
    fact1411, fact1412, fact1413, fact1414, fact1415, fact1416, fact1417, fact1418, fact1419,
    fact1420, fact1423, fact1424, fact1425, fact1427, fact1429, fact1431⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises471 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) = (fun i ↦ (134220896 :
    Nat).testBit i.val) :=
  Core.mk_realises 134220896 (dec_false fact1388) (dec_false fact1389) (dec_false fact1393)
    (dec_false fact1394) (dec_false fact1395) (dec_true fact1397) (dec_true fact1399) (dec_false
    fact1401) (dec_false fact1403) (dec_false fact1405) (dec_true fact1407) (dec_true fact1391)
    (dec_false fact1392) (dec_false fact1409) (dec_false fact1411) (dec_false fact1412) (dec_false
    fact1413) (dec_false fact1414) (dec_false fact1415) (dec_false fact1416) (dec_false fact1417)
    (dec_false fact1418) (dec_false fact1419) (dec_false fact1420) (dec_false fact1423) (dec_false
    fact1424) (dec_false fact1425) (dec_true fact1427) (dec_false fact1429) (dec_false fact1431)

/-- Existence of the indicated topological profile. -/
theorem existsRow471 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220896 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))), inferInstance, realises471⟩
-- 000001000011100000000000000100: indiscrete-loop-blowup(uniform-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness485 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))))) := ⟨fact1433, fact1434, fact1435,
    fact1436, fact1437, fact1438, fact1440, fact1442, fact1444, fact1446, fact1447, fact1448,
    fact1450, fact1452, fact1454, fact1455, fact1456, fact1457, fact1458, fact1459, fact1460,
    fact1461, fact1462, fact1463, fact1466, fact1467, fact1468, fact1469, fact1471, fact1473⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises485 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))) = (fun i ↦ (134224928 :
    Nat).testBit i.val) :=
  Core.mk_realises 134224928 (dec_false fact1433) (dec_false fact1434) (dec_false fact1435)
    (dec_false fact1436) (dec_false fact1437) (dec_true fact1438) (dec_false fact1440) (dec_false
    fact1442) (dec_false fact1444) (dec_false fact1446) (dec_true fact1447) (dec_true fact1448)
    (dec_true fact1450) (dec_false fact1452) (dec_false fact1454) (dec_false fact1455) (dec_false
    fact1456) (dec_false fact1457) (dec_false fact1458) (dec_false fact1459) (dec_false fact1460)
    (dec_false fact1461) (dec_false fact1462) (dec_false fact1463) (dec_false fact1466) (dec_false
    fact1467) (dec_false fact1468) (dec_true fact1469) (dec_false fact1471) (dec_false fact1473)

/-- Existence of the indicated topological profile. -/
theorem existsRow485 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224928 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))), inferInstance, realises485⟩
-- 111111000011100000000000000100: uniform-cone(mysior-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness487 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧
    (T1Space (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧ (T2Space
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧ (T25Space
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))) ∧ (RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Mysior)))) := ⟨fact1210, fact1212, fact1214,
    fact1216, fact1218, fact1220, fact1439, fact1441, fact1443, fact1445, fact1241, fact1234,
    fact1449, fact1451, fact1453, fact1474, fact1235, fact1475, fact1476, fact1237, fact1244,
    fact1246, fact1477, fact1249, fact1243, fact1242, fact1478, fact1254, fact1470, fact1472⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises487 : Core.studyRow (TopologyByExample.UniformCone (TopologyByExample.Mysior)) =
    (fun i ↦ (134224959 : Nat).testBit i.val) :=
  Core.mk_realises 134224959 (dec_true fact1210) (dec_true fact1212) (dec_true fact1214) (dec_true
    fact1216) (dec_true fact1218) (dec_true fact1220) (dec_false fact1439) (dec_false fact1441)
    (dec_false fact1443) (dec_false fact1445) (dec_true fact1241) (dec_true fact1234) (dec_true
    fact1449) (dec_false fact1451) (dec_false fact1453) (dec_false fact1474) (dec_false fact1235)
    (dec_false fact1475) (dec_false fact1476) (dec_false fact1237) (dec_false fact1244) (dec_false
    fact1246) (dec_false fact1477) (dec_false fact1249) (dec_false fact1243) (dec_false fact1242)
    (dec_false fact1478) (dec_true fact1254) (dec_false fact1470) (dec_false fact1472)

/-- Existence of the indicated topological profile. -/
theorem existsRow487 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224959 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.Mysior)), inferInstance, realises487⟩
-- 111111100011100000000000000100: uniform-cone(mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness489 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) ∧
    (T1Space (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) ∧ (T2Space
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) ∧ (T25Space
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)))) := ⟨fact1479, fact1480, fact1481, fact1482, fact1483,
    fact1396, fact1398, fact1400, fact1402, fact1404, fact1406, fact1390, fact1484, fact1408,
    fact1410, fact1485, fact1486, fact1487, fact1488, fact1490, fact1493, fact1494, fact1495,
    fact1496, fact1492, fact1491, fact1497, fact1426, fact1428, fact1430⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises489 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.MADPsiSpace)) = (fun i ↦ (134225023 : Nat).testBit i.val) :=
  Core.mk_realises 134225023 (dec_true fact1479) (dec_true fact1480) (dec_true fact1481) (dec_true
    fact1482) (dec_true fact1483) (dec_true fact1396) (dec_true fact1398) (dec_false fact1400)
    (dec_false fact1402) (dec_false fact1404) (dec_true fact1406) (dec_true fact1390) (dec_true
    fact1484) (dec_false fact1408) (dec_false fact1410) (dec_false fact1485) (dec_false fact1486)
    (dec_false fact1487) (dec_false fact1488) (dec_false fact1490) (dec_false fact1493) (dec_false
    fact1494) (dec_false fact1495) (dec_false fact1496) (dec_false fact1492) (dec_false fact1491)
    (dec_false fact1497) (dec_true fact1426) (dec_false fact1428) (dec_false fact1430)

/-- Existence of the indicated topological profile. -/
theorem existsRow489 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225023 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.MADPsiSpace)), inferInstance, realises489⟩
-- 000001111000010000000000000100: sum(long-circle, indiscrete-loop-blowup(long-line))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09
